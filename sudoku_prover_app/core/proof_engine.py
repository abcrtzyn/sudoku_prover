
from contextlib import contextmanager
from copy import deepcopy
from dataclasses import dataclass
import functools
from typing import Any, Callable, Concatenate, Generator, Iterable, List, ParamSpec, Tuple, cast

from sudoku_prover_app.core.argument_parser import parse_args
from sudoku_prover_app.core.constraint_registry import Constraint
from sudoku_prover_app.core.tactic_registry import command_registry
from sudoku_prover_app.core.core_types import CommandError, CommandOutcome, CommandStatus, CommandTemplate, LeanCheckError, LeanCheckResult, ProofGenerator, RunFunc
from sudoku_prover_app.io.file_exporter import export_file
from sudoku_prover_app.core.journal import Journal, PendingStep, State

CONTROLS = {'save', 'undo', 'list-cmd', 'list-hyp', 'print-state', 'exit'}


# TODO, make this an environment variable I guess
USE_DUMMY = False
if USE_DUMMY:
    print('warning, using the dummy lean repl')
    print('change USE_DUMMY in ProofEngine to False before push')
    from sudoku_prover_app.core.dummy_lean_repl import LeanLspRepl
else:
    from sudoku_prover_app.core.lean_repl import LeanLspRepl

from sudoku_prover_app.core.puzzle import Puzzle

from pathlib import Path


REPO_ROOT = Path(__file__).resolve().parent.parent.parent



word_to_number = {
    'one': 1,
    'two': 2,
    'three': 3,
    'four': 4,
    'five': 5,
}


@dataclass
class CloseSubproofInfo:
    start_delta: int
    start_snapshot: State
    pending_step: PendingStep


@dataclass
class CommandTransaction:
    current: State
    journal: Journal
    pending_step: PendingStep
    proof_level: int
    place_dot: bool
    closed_subproofs: List[CloseSubproofInfo]
    macro_depth: int
    terminal_prompt: str
    generating: bool
    batch_mode: bool
    generator_advanced: bool = False


P = ParamSpec("P")

class ProofEngine:
    def __enter__(self):
        return self.setup()
    
    def close(self):
        self.repl.close()

    def __exit__(self, *args): # pyright: ignore[reportMissingParameterType, reportUnknownParameterType]
        self.close()

    def __init__(self, puzzle: Puzzle):
        self.repl = LeanLspRepl(REPO_ROOT)
        """The REPL object, ProofEngine sends the proof text to check it"""

        self.puzzle: Puzzle = puzzle
        """The puzzle information"""

        self._active_gen: ProofGenerator
        """The active proof generator"""

        self.terminal_prompt: str
        """The current prompt seen from the terminal UI"""

        self.journal: Journal = Journal(None)
        """The thing that keeps track of all the completed proof steps"""

        self.proof_level = 0
        """Indicates level of subproof. 0 is the top level. Any lemma or have increases this by one"""

        self._place_dot: bool = False
        """Whether to place a dot on the next line of Lean code. Set using engine.place_dot(), reset after using engine.tactic()"""

        self._macro_depth = 0
        self._closed_subproofs: List[CloseSubproofInfo] = []
        """List of subproofs to be closed when the current command finishes"""

        self._batch_mode = False
        """Flag if batch mode is on. Is only modified for execute_batch. Runs all commands, but doesn't check the proof until the end"""

        self._invalid_reason: str | None = None
        self._current_transaction: CommandTransaction | None = None
        
        self._setup_state: State | None = None
        """A copy of the state right after the puzzle setup.
        Used to begin reconstruction"""

        self._setup_journal: Journal | None = None
        """A copy of the journal right after the puzzle setup.
        Used as the starting point of reconstruction"""

        # generating is the generator rollback safety flag
        # if it is False, then no changes have been made to the state, we can safely enter another command without issue
        # if it is True, any errors must crash because they have modified the state of the active generator.
        # note that the active generator is the hardest part to rollback from, the prepared changes variables are super easy to clear.
        # eventually it can be possible to rollback using undo reconstruct logic
        # also see command_flow
        self.generating: bool = True
        """Whether the engine is in generating mode. 
        
        If false, no changes have been made to state, We can safely enter a new command. 
        
        If true, any errors must crash because the state and the active generator has been modified.
        
        If an error occurs while generating, we must reconstruct"""

        self._pending_step = PendingStep()
        """Everything created by the current command/batch
        
        engine.commit adds them to the journal"""

    ### CURRENT TRANSACTION DATA STUFF
    ### ALL ABOUT FIGURING OUT HOW TO CHANGE IT AND STUFF
    ### STUFF STUFF STUFF...
    @property
    def pending_step(self) -> PendingStep:
        return self._pending_step

    def _require_generating(self) -> None:
        if not self.generating:
            raise RuntimeError(
                'Pending step changes can only be staged while the engine is generating.'
            )

    def _update_pending_step(self, update: Callable[[PendingStep], PendingStep]) -> None:
        self._require_generating()
        self._pending_step = update(self._pending_step)

    @contextmanager
    def _generating_scope(self):
        """Temporarily turn on generating if it wasn't already"""
        was_generating = self.generating
        self.generating = True
        try:
            yield
        finally:
            self.generating = was_generating

    def stage_lean_text(self, lean_code: str) -> None:
        """Add proof text to the current pending delta step. 
        
        Do not use this method directly unless you know what you are doing
        Most tactics should use the `engine.tactic` method to add proof text
        """

        self._update_pending_step(
            lambda pending: pending.with_lean_code(lean_code)
        )

    def stage_grid_change(self, cell: int, value: int | str | None) -> None:
        """Add a change to the grid to the current pending delta step. adding the value/digit at cell cell"""
        self._update_pending_step(
            lambda pending: pending.with_grid_change(cell, value)
        )

    def stage_elimination_change(
        self,
        cell: int,
        digit: int | str,
        reason: Tuple[str, Any] | None,
    ) -> None:
        """Add an cell-digit eliminaiton to the current pending delta step"""
        self._update_pending_step(
            lambda pending: pending.with_elimination_change(cell, digit, reason)
        )

    def stage_hypothesis_change(
        self,
        name: str,
        constraint: Constraint | None,
    ) -> None:
        """Add a constraint/hypothesis to the current pending delta step"""
        self._update_pending_step(
            lambda pending: pending.with_hypothesis_change(name, constraint)
        )

    def setup(self):
        """Set up the lean file, and the state variable we are working on
        
        Basically means creating the puzzle header in Lean, getting all the definition in there and stuff imported
        
        But also initializing all the puzzle constraints"""
        self.repl.open()

        self.current = State([None] * self.puzzle.cell_count)

        try:
            self.generating = True
            # imports
            import_text = ''
            for imp in ['Mathlib.Tactic.IntervalCases','SudokuProverLogic.Basic',
                        f'SudokuProverLogic.{self.puzzle.symbols_str}','SudokuProverLogic.Tactics'] + self.puzzle.lean_imports:
                import_text += f'import {imp}\n'
            
            self.tactic(import_text)
            self.command_internal('imports')
            self.journal.protected_steps += 1

            self.generating = True
            # set options, maybe we will format how lean wants later, but I don't care
            options_text = 'set_option linter.style.whitespace false\nset_option linter.style.longLine false\n'
            self.tactic(options_text)
            self.command_internal('lint options')
            self.journal.protected_steps += 1
            
            self.generating = True
            # give the puzzle to Lean
            puzzle_text = self.puzzle.generate_lean_structure()
            self.tactic(puzzle_text)
            self.command_internal('puzzle def')
            self.journal.protected_steps += 1

            self.generating = True
            
            # TODO This constraint initialization section needs more work
            # getting the initialize function to add the hypothesis to prepared is step one.
            # we may want a post init stage to mark eliminations after givens
            # or just do the givens first?
            # or make the user do the initial elimination steps?
            
            for hyp_name, constraint in self.puzzle.qualified_constraints():
                constraint.initialize(self, hyp_name)
            

            # get a new line in there for spacing reasons
            self.tactic('')
            self.command_internal('intialize constraints')
            self.journal.protected_steps += 1

            
            self._setup_state = self.current.copy()
            self._setup_journal = self.journal.copy()
            
            self._active_gen = self.main()
            result = next(self._active_gen)
            if isinstance(result, CommandError):
                raise result
            self.terminal_prompt = result
        except:
            self.close()
            raise

        return self


    def commit(self,cmd: str, proof_state: List[str] | None):
        """Commit work to the journal and update state
        
        Add the user command run to the pending step, add the delta to the journal and current state"""
        self._update_pending_step(
            lambda pending: pending.with_user_command(cmd)
        )
        delta = self._pending_step.to_delta(self.current)
        self.journal.add(delta)
        self.current.add_delta(delta,proof_state)
        # clear the pending step, back to fresh
        self._update_pending_step(lambda _pending: PendingStep())
        # we are no longer generating
        self.generating = False

    def _capture_command_transaction(self) -> CommandTransaction:
        return CommandTransaction(
            self.current.copy(),
            self.journal.copy(),
            self.pending_step.copy(),
            self.proof_level,
            self._place_dot,
            deepcopy(self._closed_subproofs),
            self._macro_depth,
            self.terminal_prompt,
            self.generating,
            self._batch_mode,
        )

    def _rollback_command_transaction(self, transaction: CommandTransaction) -> None:
        self.generating = True
        self.current = transaction.current.copy()
        self.journal = transaction.journal.copy()
        self._update_pending_step(
            lambda _pending: transaction.pending_step.copy()
        )
        self.proof_level = transaction.proof_level
        self._place_dot = transaction.place_dot
        self._closed_subproofs = deepcopy(transaction.closed_subproofs)
        self._macro_depth = transaction.macro_depth
        self.terminal_prompt = transaction.terminal_prompt
        self._batch_mode = transaction.batch_mode

        if transaction.generator_advanced:
            if transaction.batch_mode:
                self._invalid_reason = 'batch command failed; discard and reconstruct the engine'
            else:
                try:
                    self.reconstruct()
                except Exception as error:
                    self._invalid_reason = f'command recovery failed: {error}'
                    raise
        else:
            self.generating = transaction.generating

    def command(self, cmd: str) -> str | None:
        """The main interface to the proof engine from the UI, run a command here"""
        return self.execute_command(cmd).prompt

    def command_internal(self,cmd:str):
        """internal run prepared and commit, used for setup and such"""
        result = self.check_current_document()
        self.commit(cmd,result.goals)

    def execute_command(self, cmd: str) -> CommandOutcome:
        """Execute one command as a transaction while retaining the legacy prompt API."""
        if self._invalid_reason is not None:
            raise RuntimeError(f'engine is invalid: {self._invalid_reason}')

        transaction = self._capture_command_transaction()
        self._current_transaction = transaction
        prior_command_count = len(self.current.commands_list)
        try:
            prompt = self._command_impl(cmd)
        except Exception as error:
            try:
                self._rollback_command_transaction(transaction)
            except Exception as recovery_error:
                self._invalid_reason = str(recovery_error)
                error.add_note(f'Engine recovery also failed: {recovery_error}')
            finally:
                self._current_transaction = None
            raise
        self._current_transaction = None

        command_name = cmd.split(maxsplit=1)[0] if cmd.split() else ''
        if len(self.current.commands_list) > prior_command_count:
            return CommandOutcome(CommandStatus.COMMITTED, prompt)
        if command_name in CONTROLS or not command_name:
            return CommandOutcome(CommandStatus.CONTROL, prompt)

        self._rollback_command_transaction(transaction)
        return CommandOutcome(CommandStatus.REJECTED, prompt)

    def _command_impl(self,cmd:str):
        """user input function, given a command, gives it to the active proof generator,
        returns with the next user prompt"""

        if not cmd.strip():
            print('no command given, no action taken')
            return
        args = cmd.split(maxsplit=1)
        name = args[0]
        params_str = args[1] if len(args) > 1 else ''
        
        # find the right commamnd
        # ui commands first
        if name in CONTROLS:
            # NOTE, every single one of these ui commands must exit, return or raise an error
            # I guess at this point, if they don't they will error because they arent in the command_registry
            match name:
                case 'exit':
                    exit(0)
                case 'save':
                    if params_str.count(' ') > 0:
                        print('expected "save filepath"')
                        return
                    export_file(params_str,self.puzzle,self.journal.export_commands())
                    return
                case 'undo':
                    return self.undo()
                case 'list-cmd':
                    print('\n'.join(command_registry.commands.keys()))
                    return
                case 'list-hyp':
                    for name, constraint in self.current.hypotheses.items():
                        print(name,': ',constraint.lean_code,sep='')
                    return
                case 'print-state':
                    print(self.current)
                    return
                case _:
                    raise NotImplementedError(f'no implementation for ui command "{name}"')
                
        # done with cli commands, now for regular commands

        if name not in command_registry.commands:
            print(f'Unknown command {name}')
            return
        
        entry = command_registry.commands[name]
        func = entry.func

        try:
            parsed_args = parse_args(self,params_str, entry.arguments)
        except ValueError as e:
            print('error in argument parsing')
            print(type(e), e)
            return

        
        # now we have the command and the args
        try:
            proof_gen = func(self,*parsed_args)
        except CommandError as e:
            print(e)
            return

        try:
            if self._current_transaction is not None:
                self._current_transaction.generator_advanced = True
            result = self._active_gen.send(proof_gen)
            if isinstance(result, CommandError):
                raise result
            self.terminal_prompt = result
        except CommandError as e:
            print(e)
            # this is a safe error
            return

        if self._batch_mode:
            goals = None
        else:
            check_result = self.check_current_document()
            goals = check_result.goals
        # this code is good, lets commit it
        self.commit(cmd, goals)

        self._collapse_closed_subproofs()

        return self.terminal_prompt

    def _collapse_closed_subproofs(self) -> None:
        while self._closed_subproofs:
            closed_subproof = self._closed_subproofs.pop(0)
            start_delta = closed_subproof.start_delta
            pre_subproof_state = closed_subproof.start_snapshot
            proof = self.journal.pop_subproof(start_delta)
            pending_step = closed_subproof.pending_step.with_proof_history(
                proof.commands(),
                proof.lean_code_file(),
            )
            proof_state = self.current.proof_state
            delta = pending_step.to_delta(pre_subproof_state)
            self.journal.add(delta)
            self.current = pre_subproof_state
            self.current.add_delta(delta,proof_state)

    def check_current_document(self) -> LeanCheckResult:
        """Synchronize the current Lean document and refresh the known goals."""
        result = self.repl.check_code(self.current.lean_file + self.pending_step.lean_code)
        self.current.proof_state = result.goals
        return result

    @contextmanager
    def _batch_scope(self):
        """Turn on batch mode and turn it off when we are done"""
        if self._batch_mode == True:            
            raise RuntimeError('Batch execution is already active, it does not make sense to do a batch in a batch')
        
        self._batch_mode = True
        
        try:
            yield
        finally:
            self._batch_mode = False


    def execute_batch(
        self,
        commands: Iterable[str | Tuple[str, int]],
        source_name: str | None = None,
    ) -> str:
        """Replay commands one at a time, journal entries are as normal, but skip proof checks until the very end
        
        commands should be a iterable of strings
        
        If running from a file, you can zip with line numbers and provide a file name in source_name
        Location of an error will be reported if possible"""
            
        with self._batch_scope():
            completed = 0
            command_ranges: List[Tuple[int, int, str, int | None]] = []
            try:
                for item in commands:
                    if isinstance(item, tuple):
                        cmd, line_number = item
                    else:
                        cmd, line_number = item, None
                    if not cmd.strip():
                        continue

                    lean_start = self.current.lean_file.count('\n')
                    try:
                        outcome = self.execute_command(cmd)
                    except Exception as error:
                        if source_name is not None and line_number is not None:
                            error.add_note(f'{source_name}:{line_number} produced this error.')
                        raise

                    if outcome.status is not CommandStatus.COMMITTED:
                        error = ValueError(f'Command did not execute: {cmd}')
                        if source_name is not None and line_number is not None:
                            error.add_note(f'{source_name}:{line_number} produced this error.')
                        raise error
                    lean_end = self.current.lean_file.count('\n')
                    command_ranges.append((lean_start, lean_end, cmd, line_number))
                    completed += 1

                try:
                    self.check_current_document()
                except LeanCheckError as error:
                    if source_name is not None:
                        for diagnostic in error.diagnostics:
                            if diagnostic.start_line is None:
                                continue
                            for start, end, command, line_number in command_ranges:
                                if line_number is not None and start <= diagnostic.start_line <= end:
                                    error.add_note(
                                        f'{source_name}:{line_number}: Lean diagnostic in "{command}": '
                                        f'{diagnostic.message}'
                                    )
                                    break
                        error.add_note(
                            f'Lean rejected the replayed document from {source_name} '
                            f'after {completed} commands.'
                        )
                    raise
                except Exception as error:
                    if source_name is not None:
                        error.add_note(
                            f'Lean rejected the replayed document from {source_name} '
                            f'after {completed} commands.'
                        )
                    raise
            except Exception as error:
                self._invalid_reason = f'batch replay failed: {error}'
                raise
            
        return self.terminal_prompt

    def undo(self) -> str:
        """Undo the latest user command/subproof and rebuild the active proof flow."""
        self.journal.pop()
        self.reconstruct()
        return self.terminal_prompt

    def reconstruct(self) -> str:
        """Recreate the proof state from the beginning"""

        # TODO, keep track of the last 0 proof level state is and use that rather than going back to the beginning
        # The longest part of the proof generation is checking, so batch mode will actually make this run pretty quick

        if self._setup_state is None or self._setup_journal is None:
            raise RuntimeError('engine setup snapshot is unavailable')

        # get the commands from the journal (does not include the setup)
        commands = list(self.journal.export_commands())
        # go back to the setup state
        self.current = self._setup_state.copy()
        self.journal = self._setup_journal.copy()
        # clear any variables
        self._closed_subproofs.clear()
        self._macro_depth = 0
        self._batch_mode = False
        self.proof_level = 0
        self._place_dot = False
        with self._generating_scope():
            self._update_pending_step(lambda _pending: PendingStep())
        self._invalid_reason = None
        # set the generator to main
        self._active_gen = self.main()
        result = next(self._active_gen)

        if isinstance(result, CommandError): # this will never happen here
            raise result
        
        self.terminal_prompt = result

        if commands:
            self.execute_batch(commands)
        
        return self.terminal_prompt

    def main(self) -> Generator[str|CommandError,ProofGenerator,None]:
        """top level proof"""
        while True:
            gen = yield ''
            while True:
                try:
                    yield from gen
                    break
                except CommandError as e:
                    gen = yield e


    @staticmethod
    def command_flow(func: Callable[Concatenate['ProofEngine',P], CommandTemplate]) -> Callable[Concatenate['ProofEngine',P],ProofGenerator]:
        """command flow is the wrapper that creates a whole bunch of safety logic
        every text generating command must use this to ensure that clean rollback is possible
        I suggest looking at example functions, but basically every command must
        - yield a validate function that checks that the user provided arguments are valid
        - yield a run function that makes changes to prepared variables like lean_code and grid_changes
        If your generator is being run by a macro that has already validated the arguments (is in generating mode), the validate function will be skipped.
        Any calculation and validation can occur in top level in the function, but it will be subject to the execution status ProofEngine.generating.
        """

        @functools.wraps(func)
        def wrapper(_self: 'ProofEngine', *args: P.args, **kwargs: P.kwargs) -> ProofGenerator:
            
            setup_gen = func(_self, *args, **kwargs)
            # get the user input validate function
            try:
                validate_func = next(setup_gen)
            except StopIteration:
                # the developer did not yield a validate function
                raise Exception("Command must yield a validate function.")
            except CommandError as e:
                # if command error happened, the developer raised a command error and they shouldn't have
                raise Exception('function should not raise a CommandError, it is reserved for internal use', e)
            except Exception as e:
                # the top level function code raised an error, raise it as a command error if we aren't generating yet
                if not _self.generating:
                    raise CommandError(e)
                # else, raise normally
                raise

            # do user input validation
            if not _self.generating:
                try:
                    validate_func()
                except CommandError as e:
                    raise Exception('validate should not raise a CommandError, it is reserved for internal use', e)
                except Exception as e:
                    # Top-level code didn't run yet, so it's safe to wrap
                    raise CommandError(e)

            # get the run function from the return of the generator
            try:
                # expecting stop iteration or any other error
                next(setup_gen)
            except StopIteration as e:
                run_func = cast(RunFunc,e.value)
            except CommandError as e:
                # if command error happened, the developer raised a command error and they shouldn't have
                raise Exception('function should not raise a CommandError, it is reserved for internal use', e)
            except Exception as e:
                # the top level function code raised an error, raise it as a command error if we aren't generating yet
                if not _self.generating:
                    raise CommandError(e)
                # else, raise normally
                raise
            else:
                raise RuntimeError("Command must return with the run function, not yield another value")

            _self.generating = True
            # execute, run the function, or yield from the generator, any errors here are passed down
            if gen := run_func():
                yield from gen
        
        wrapper._is_command_flow = True # pyright: ignore[reportAttributeAccessIssue]
        return wrapper



    @contextmanager
    def macro_execution(self):
        self._macro_depth += 1
        try:
            yield
        finally:
            self._macro_depth -= 1

    def compose_macro(
        self,
        command_flow: ProofGenerator,
        child_commands: Iterable[ProofGenerator],
    ) -> ProofGenerator:
        """Drive a command flow with scripted children, yielding only unscripted prompts."""
        def run() -> ProofGenerator:
            with self.macro_execution():
                children = iter(child_commands)
                try:
                    prompt = next(command_flow)
                except StopIteration:
                    return

                while True:
                    if isinstance(prompt, CommandError):
                        child = yield prompt
                    else:
                        try:
                            child = next(children)
                        except StopIteration:
                            child = yield prompt
                    try:
                        prompt = command_flow.send(child)
                    except StopIteration:
                        sentinel = object()
                        if next(children, sentinel) is not sentinel:
                            raise RuntimeError('macro supplied more child commands than the proof requested')
                        return

        return run()

    @contextmanager
    def subproof(self):
        """Handles subproof logic
        1. keep whatever commands and code is in the current pending step
        2. hold back whatever state changes (grid, eliminations, hypotheses) to be proved by the subproof
        3. execute the subproof
        4. add the state changes to state, or create a CloseSubproof info
        """

        pending_output, state_changes = self.pending_step.take_state_changes()
        self._update_pending_step(lambda _pending: pending_output)
        
        if self._macro_depth > 0:
            # if we are in a macro
            try:
                # go do the subproof
                yield
            finally:
                # add back in the state changes proved in the subproof
                with self._generating_scope():
                    self._update_pending_step(
                        lambda pending: pending.with_state_changes(state_changes)
                    )
        else:
            # if we are not in a macro
            pre_subproof_state = self.current.copy()
            # find the current spot in the journal
            start_delta = len(self.journal)
            try:
                # do the subproof
                yield
            finally:
                # add this as a closed subproof
                self._closed_subproofs.append(
                    CloseSubproofInfo(
                        start_delta,
                        pre_subproof_state,
                        state_changes,
                    )
                )


    def do_subproof(self, prompt: str) -> ProofGenerator:
        """Open the subproof, get a command to prove the subproof, and finish once the proof is complete"""
        with self.subproof():
            # go get a command to run, TODO or take from parameters
            gen = yield prompt
            while True:
                try:
                    yield from gen
                    break
                except CommandError as e:
                    gen = yield e

    def place_dot(self):
        """Place a center dot on the next line of Lean code"""
        self._place_dot = True

    @contextmanager
    def indent(self):
        """Increments proof level, and decrements after."""
        self.proof_level += 1
        try:
            yield
        finally:
            self.proof_level -= 1

    def tactic(self, tactic: str):
        """Append Lean text to the pending step. This figures the indent and dot placement"""

        tactic_text = ''
        for line in tactic.splitlines(True):
            tactic_text += f'{'  '*(self.proof_level-self._place_dot)}{'· ' if self._place_dot else ''}{line}'
            self._place_dot = False

        # print(tactic_text)
        self.stage_lean_text(tactic_text + '\n')
        

#     def _execute_or_prompt(self, command: Generator[str, str, None] | None, prompt: str) -> Generator[str, str, None]:
#         """if a command is given, run the command, else, get one from the interface and run it"""
#         if command is not None:
#             yield from command
#         else:
#             cmd = yield prompt
#             yield from self.handle_input(cmd)
    
#     def _execute_dict_or_prompt[K](self, commands: Dict[K,Generator[str,str,None]] | None, key: K, prompt: str) -> Generator[str, str, None]:
#         """if a command is given, run the command, else, get one from the interface and run it"""
#         if commands is not None and key in commands:
#             yield from commands[key]
#         else:
#             cmd = yield prompt
#             yield from self.handle_input(cmd)

    @command_registry.register('finish',[])
    @command_flow
    def finish(self):
        """Where all the digits are known, this function finishes out the proof.
        This finishes out the proof by 
        - creating the function g, 
        - proving it satisfies all constraints (which could need some proof help, but most of it should be automatic)
        - showing that it is the only function using all the proofs of each digit that were created in the solving process"""
        
        # going to be using it a lot, so local variable
        grid = self.current.grid
        
        def validate():
            if any([x is None for x in grid]):
                # not all digits are known.
                raise ValueError('Not all digits are solved, can not finish proof')
        
        yield validate

        def run() -> None:
            self.tactic(f'theorem SolvePuzzle {{S : Set (Nat → {self.puzzle.symbols_str})}} (H : ∀ f, f ∈ S ↔ Puzzle f): ∃! (g: Nat -> {self.puzzle.symbols_str}), g ∈ S := by')
            self.proof_level += 1

            # create the function g and use it
            # using the digits proved to create the function
            self.tactic(
f"""let digits: Array {self.puzzle.symbols_str} := #{str(grid).replace("'","")}
-- for use later, say how long it is
have len: digits.size = {len(grid)} := by decide
-- define the function g and use it
let g : Nat → {self.puzzle.symbols_str} := fun x => digits[x]? |>.getD {self.puzzle.symbols[0]}
use g
constructor -- splits into testing constraints and uniqueness
· simp only
  apply (H g).mpr""")
            self.proof_level += 1
            # next is to prove that obeys the constraints of the puzzle
            # this is done by splitting up the structure
            # at this point it is all hard coded to the specific puzzle
            # later there will be functions to prove UniqueSet constraints, theromemeters, etc.
            self.tactic(
"""constructor
· -- outside the grid
  intro n hn
  unfold g
  conv => enter [1, 1]; apply Array.getElem?_eq_none (by {rw [len]; assumption})
  simp"""
            )
            self.proof_level += 1
            # this relies on the order of .items() and values() being consistent, we can change data structures to a list or something if that ends up not being true
            for _, constraint in self.puzzle.top_level_constraints():
                self.place_dot()
                constraint.finish(self)

            self.proof_level -= 1
            # uniqueness start here
            self.place_dot()
            self.tactic(
f"""intro h hh
replace H := (H h).mp hh
ext x
by_cases xin: x < {len(grid)}
· interval_cases x"""
            )
            self.proof_level += 2
            # now to get the proof for each cell
            for cell in range(len(grid)):
                self.place_dot()
                self.tactic(f'exact (c{cell} H)')
            self.proof_level -= 1
            # and handle the outside the grid normalization
            self.place_dot()
            self.tactic(
f"""rw [H.outside_grid]
· unfold g
  simp at xin
  conv => enter [2,1]; apply Array.getElem?_eq_none (by {{rw [len]; assumption}})
  simp
push_neg at xin
apply xin"""
            )

            self.proof_level -= 3


            # proof complete
            # print(self.repl.full_text)

            # if not diags:
            #     return
            # for diag in diags:
            #     print('Lean diag level',diag['severity'])
            #     print(diag['fullRange'],diag['range'])
            #     print(diag['message'])

            # raise Exception()
            return


        return run
    

# Undo should be within reach.
# I belive the issue we will run into is that we still need to update state (even in collapsed subproofs)
# so that the commands know what they are dealing with
# This will be true for all macro commands, including naked_single, even if it doesn't matter as much
# There will have to be commits to change grid state, and the user command level commits to change the user commands and lean code


#     def undo(self):
#         # just get rid of the last command
#         try:
#             self.journal.pop()
#         except ValueError:
#             raise RuntimeError('no steps to undo')
        
#         # recreate the world
#         self.reconstruct()

#     def reconstruct(self):
#         # find the latest top level snapshot
#         self.current = State() # TODO, this just always chooses initial, it should take the most recent top level snapshot
#         self._active_gen = self.controller()
#         self.terminal_prompt = next(self._active_gen)

#         self.is_reconstructing = True

#         for command in self.journal.commands():
#             self.terminal_prompt = self._active_gen.send(command)

#         # after this proocess, _active_gen is in the correct position
#         self.is_reconstructing = False

#         # recreate the current state
#         self.current.add_journal(self.journal)
#         # update the lean server too
#         goals, _ = self.repl.check_code(self.current.lean_file)
#         # keep the proof state
#         self.current.proof_state = goals
