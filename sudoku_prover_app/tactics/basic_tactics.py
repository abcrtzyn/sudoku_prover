from __future__ import annotations

from dataclasses import dataclass
import re

from sudoku_prover_app.core.constraint_registry import Constraint, constraint_registry
from sudoku_prover_app.core.tactic_registry import command_registry
from sudoku_prover_app.core.proof_engine import ProofEngine, ProofGenerator



@constraint_registry.register("Given")
@dataclass(frozen=True)
class GivenDigit(Constraint):
    cell: int
    digit: int | str

    @classmethod
    def parse(cls, lean_code: str):
        
        match = re.fullmatch(r'\s*f\s+(\d+)\s*=\s*([^\s]+)\s*', lean_code)
        if match is None:
            raise ValueError(f'Could not parse given constraint: {lean_code}')
        cell = int(match.group(1))
        digit_text = match.group(2)
        digit: int | str = int(digit_text) if digit_text.isnumeric() else digit_text

        return cls(lean_code, cell, digit)

    def initialize(self, engine: ProofEngine, hyp_name: str) -> None:
        if not 0 <= self.cell < engine.puzzle.cell_count:
            raise ValueError(f'Given cell {self.cell} is outside the puzzle grid')
        if self.digit not in engine.puzzle.symbols:
            raise ValueError(f'Could not unify {self.digit} with anything in {engine.puzzle.symbols}')
        if self.cell in engine.pending_step.grid_changes:
            if engine.pending_step.grid_changes[self.cell] != self.digit:
                raise ValueError(f'Conflicting givens for cell {self.cell}')
            return
        
        engine.tactic(f"lemma c{self.cell} {{f: Nat -> {engine.puzzle.symbols_str}}} (P: Puzzle f): f {self.cell} = {self.digit} := P.{hyp_name}")
        engine.stage_grid_change(self.cell, self.digit)
        

    def finish(self, engine: ProofEngine) -> None:
        engine.tactic('decide')

@constraint_registry.register("UniqueSet")
@dataclass(frozen=True)
class UniqueSet(Constraint):
    cells: frozenset[int]

    @classmethod
    def parse(cls, lean_code: str):
        
        match = re.fullmatch(r'\s*UniqueSet\s+f\s*\{\s*([^{}]*)\s*\}\s*', lean_code)
        if match is None:
            raise ValueError(f'Could not parse UniqueSet constraint data: {lean_code}')
        cell_text = match.group(1).strip()
        if not cell_text:
            cells: frozenset[int] = frozenset()
        else:
            try:
                cells = frozenset(int(cell.strip()) for cell in cell_text.split(','))
            except ValueError as error:
                raise ValueError(
                    f'Could not parse cell numbers in UniqueSet data: {lean_code}'
                ) from error
        
        return cls(lean_code, cells)

    def initialize(self, engine: ProofEngine, hyp_name: str) -> None:
        engine.stage_hypothesis_change(hyp_name, self)

        # TODO add region eliminate for all given digits in the grid
        for h, constraint in engine.puzzle.qualified_constraints():
            if constraint.kind != 'Given':
                continue
            assert isinstance(constraint,GivenDigit)
            if constraint.cell in self.cells:
                # every other cell in the region gets eliminated
                for rcell in self.cells:
                    if constraint.cell != rcell:
                        engine.stage_elimination_change(
                            rcell,
                            constraint.digit,
                            ('digit_in_region',(f'P.{hyp_name}',f'P.{h}')),
                        )


    def finish(self, engine: ProofEngine) -> None:
        engine.tactic('apply injOn_by_card; decide')


def generate_elimination_proof(engine: ProofEngine,cell: int, digit: int | str, hypothesis: str):
    """Given the current cell and digit and hypothesis name to eliminate
    eliminates this contradictory case"""
    
    if engine.current.grid[cell] is not None:
        proof = f'exact digit_in_cell {hypothesis} (c{cell} P)'
        engine.tactic(f'exfalso; {proof}')
    elif cell in engine.current.eliminations and digit in engine.current.eliminations[cell]:
        elim = engine.current.eliminations[cell][digit]
        assert elim is not None, "elimitation is none after explicilty checking that it exists"
        if elim[0] == 'digit_in_region':
            proof = f'exact digit_in_region {hypothesis} {elim[1][0]} {elim[1][1]}'
        else:
            print('unknown elimination reason',elim[0])
            exit(4)
        engine.tactic(f'exfalso; {proof}')
    else:
        print(f'no elimination present for {cell} {digit}')
        exit(5)

@command_registry.register('have',['term','line'])
@ProofEngine.command_flow
def have(engine: ProofEngine, name: str, goal: str):
    """generates a have goal in Lean, can be anything at this point, there will be rules later..."""

    yield lambda: None

    def run() -> ProofGenerator:
        # if it is a top level goal, need to start a new lemma, otherwise do a have statement
        if engine.proof_level == 0:
            engine.tactic(f"lemma {name} {{f: Nat -> {engine.puzzle.symbols_str}}} (P: Puzzle f): {goal} := by")
        else:
            engine.tactic(f"have {name}: {goal} := by")
        with engine.indent():
            yield from engine.do_subproof(goal)
            
        if engine.proof_level == 0:
            # add a newline for top level goals.
            engine.tactic('')

    return run
    
@command_registry.register('fill',['cell','symbol'])
@ProofEngine.command_flow
def fill(engine: ProofEngine, cell: int, digit: int):
    """special case to fill a cell with a digit, creates the goal and after is proved, adds it to the datastructures and creates eliminations"""

    yield lambda: None

    def run() -> ProofGenerator:
        # set up what changes will occur after the subproof
        engine.stage_grid_change(cell, digit)
        # run eliminations for any UniqueSet and LockedSet
        for h, constraint in engine.current.hypotheses.items():
            if not (constraint.kind == 'UniqueSet' or constraint.kind == 'LockedSet'):
                continue
            assert isinstance(constraint,UniqueSet) # or isinstance(constraint,LockedSet)
            if cell in constraint.cells:
                # every other cell in the region gets eliminated
                for rcell in constraint.cells:
                    if cell != rcell:
                        engine.stage_elimination_change(
                            rcell,
                            digit,
                            ('digit_in_region',(f'P.{h}',f'(c{cell} P)')),
                        )

        yield from have(engine,f'c{cell}', f'f {cell} = {digit}')
        
    return run

@command_registry.register('cell_cases',['cell'])
@ProofEngine.command_flow
def cell_cases(engine: ProofEngine, cell: int):

    yield lambda: None

    def run() -> ProofGenerator:
        engine.tactic(f'cases h: f {cell}')
        
        with engine.indent():
            # we know the order of these cases, it's exactly the order of the symbols
            for digit in engine.puzzle.symbols:
                engine.place_dot()
                if cell in engine.current.eliminations and digit in engine.current.eliminations[cell]:
                    generate_elimination_proof(engine,cell,digit,'h')
                    # TODO we also need to check for accepting cases, not yet
                else:
                    yield from engine.do_subproof(f'cell_cases {digit}')
    
    return run
        

# #     def support_cases(engine, hypothesis: str, digit: int | None, commands: Dict[int,Generator[str,str,None]] | None = None) -> Generator[str,str,None]:
# #         """Does support_cases or locked_support_cases on the hypothesis and digit
# #         the hypothesis is must be of the form SupportSet {...} n or LockedSet {...} {...}
# #         This function will detect which one is needed. If the hypothesis is a locked set, a digit must be given"""
# #         for var in engine.current.proof_state.goals[0].variables:
# #             if var.name == hypothesis:
# #                 break
# #         else:
# #             print(f'could not find a hypothesis {hypothesis} in the context')
# #             exit(2)
# #         pattern = r'(?P<type>Locked|Support)Set f \{(?P<data>\d+(?:,\s*\d+)*)\} (?P<digit>\S|.+)'
# #         mat = re.match(pattern, var.t)
# #         if mat is None:
# #             print(f'{var.t} did not match the re')
# #             exit(7)
# #         region_is_locked = mat.group('type') == 'Locked'
# #         cell_set = [int(x.strip()) for x in mat.group('data').split(',')]
# #         # if it is a support set, get the digit from the hypothesis
# #         if not region_is_locked:
# #             digit = int(mat.group('digit'))
    
# #         if digit is None:
# #             print('no digit provided for locked set')
# #             exit(8)
# #         engine.tactic(f"""{'locked_support_cases' if region_is_locked else 'support_cases'} h {digit}""")
# #         with engine.indent():
# #             for cell in cell_set:
# #                 engine.place_dot()
# #                 if (engine.current.grid[cell] is not None) or (cell in engine.current.eliminations and digit in engine.current.eliminations[cell]):
# #                     engine.generate_elimination_proof(cell,digit,'h')
# #                 # TODO we also need to check for accepting cases, not yet
# #                 else:
# #                     yield from engine._execute_dict_or_prompt(commands,cell,f'support_cases {cell}')
        
    
# #     def support_cases_manual(engine, digit: int, region: str) -> Generator[str,str,None]:
# #         # couple things we have to do in order to call support cases
# #         # one, create the hypothesis to run cases on, which has many cases
# #         # is there a hypothesis by that name in the context?
# #         qualified_region_name = None
# #         if region in engine.puzzle.pythonized_constraints:
# #             # check if it is the correct size for surjective logic
# #             if engine.puzzle.pythonized_constraints[region][0] != 'UniqueSet':
# #                 raise ValueError(f'Can not do support_cases on region {region}')
# #             cells = engine.puzzle.pythonized_constraints[region][1]

# #             if len(cells) != len(engine.puzzle.symbols):
# #                 raise ValueError("can't do surjective logic on a unique set that isn't the same size as symbols")
# #             qualified_region_name = f'(region_full_locked_set H.{region})'
# #         else:
# #             for var in engine.current.proof_state.goals[0].variables:
# #                 if var.name == region:
# #                     break
# #             else:
# #                 print('could not find a region by that name in the context')
# #             # TODO for now, assume that it starts with forall f in S
# #             qualified_region_name = f'{region} f hf'
# #         engine.tactic(f'let h := {qualified_region_name}')

# #         yield from engine.support_cases('h',digit)

@command_registry.register('rfl',[])
@ProofEngine.command_flow
def rfl(engine: ProofEngine):
    yield lambda: None

    def run():
        engine.tactic('rfl')
        return

    return run

@command_registry.register('exact',['term'])
@ProofEngine.command_flow
def exact(engine: ProofEngine,hypothesis: str):
    yield lambda: None
    
    def run():
        engine.tactic(f'exact {hypothesis}')
        return

    return run

@command_registry.register('naked_single',['cell'])
@ProofEngine.command_flow
def naked_single(engine: ProofEngine,cell: int):
        
    yield lambda: None

    # first find the digit to fill (check that all digits but one are eliminated)
    if cell not in engine.current.eliminations:
        # definetely not able to eliminate the candidates
        raise ValueError(f'cell {cell} has more than one candidate, can not do naked_single')
    elims = engine.current.eliminations[cell]
        
    not_eliminated = None
    for digit in engine.puzzle.symbols:
        if digit in elims:
            continue
        # not eliminated
        if not_eliminated is None:
            not_eliminated = digit
        else:
            # there is more than one candidate
            # can not do naked single
            raise ValueError(f'cell {cell} has more than one candidate, can not do naked_single')
    
    if not_eliminated is None:
        # this cell has no candidates, solve using cell_cases instead
        raise ValueError(f'cell {cell} has no candidates, this should be solved by cell_cases')
    digit = not_eliminated
    
    
    def run() -> ProofGenerator:
        return engine.compose_macro(
            fill(engine,cell,digit),
            (cell_cases(engine,cell), rfl(engine)),
        )
    
    return run

@command_registry.register('eliminate_digit_in_region',['cell','term'])
@ProofEngine.command_flow
def eliminate_digit_in_region(engine: ProofEngine,cell: int, region_hyp: str):

    def validate():
        # make sure the cell is in the region, make sure the region_hyp is a region hyp
        hyp = engine.current.hypotheses.get(region_hyp)
        if hyp is None:
            raise ValueError(f'No such hypothesis {region_hyp}')
        if hyp.kind not in {'UniqueSet', 'LockedSet'}:
            raise ValueError(f'Hypothesis {region_hyp} is not a region')
        # is cell in the set
        # TODO need this extra validation

    yield validate

    
    def run() -> None:
        hyp = engine.current.hypotheses.get(region_hyp)
        if hyp is None:
            raise ValueError(f'No such hypothesis {region_hyp}')

        print(hyp.lean_code)
        raise NotImplementedError('eliminate digit in region is not implemented')

        return
    
    return run



# def region_eliminate(engine: ProofEngine, cell: int,digit: int|str,hypothesis_reference: str):
#     """Stage region-based eliminations for every other cell in each containing unique region."""
#     regions = {
#         constraint.name: constraint
#         for constraint in engine.puzzle.constraints_by_kind.get('UniqueSet', [])
#     }
#     regions.update({
#         constraint.name: constraint
#         for constraint in engine.current.hypotheses.get('UniqueSet', [])
#     })

#     for constraint in regions.values():
#         if not isinstance(constraint, UniqueSet) or not isinstance(constraint.data, UniqueSetData):
#             raise TypeError(f'UniqueSet constraint {constraint.name} has invalid parsed data')
#         if cell not in constraint.data.cells:
#             continue
#         for region_cell in constraint.data.cells:
#             if region_cell == cell:
#                 continue
#             engine.pending_step.elimination_changes[region_cell][digit] = (
#                 'digit_in_region',
#                 (cell, constraint.name, hypothesis_reference),
#             )
