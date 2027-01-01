from collections import defaultdict
from types import SimpleNamespace
from typing import Any, Dict, List, Mapping, Tuple, cast

import pytest

from sudoku_prover_app.core.constraint_registry import Constraint
from sudoku_prover_app.core.journal import Journal, PendingStep, State
from sudoku_prover_app.core.proof_engine import ProofEngine
from sudoku_prover_app.tactics import basic_tactics
from sudoku_prover_app.core.core_types import LeanCheckError, LeanCheckResult, LeanDiagnostic


class FakeLeanRepl:
    def __init__(self, error: Exception | None = None):
        self.calls: List[str] = []
        self.error = error

    def check_code(self, full_text: str) -> LeanCheckResult:
        self.calls.append(full_text)
        if self.error is not None:
            raise self.error
        return LeanCheckResult([], [])


class TestBatchExecution:
    def assert_history_projection(self, engine: ProofEngine) -> None:
        assert engine.current.commands_list == list(engine.journal.commands())
        assert engine.current.lean_file == engine.journal.lean_code_file()

    def make_engine(self, repl: FakeLeanRepl | None = None) -> ProofEngine:
        engine = cast(Any, ProofEngine.__new__(ProofEngine))
        fake_repl = repl or FakeLeanRepl()
        engine.repl = fake_repl
        engine.puzzle = SimpleNamespace(
            cell_count=0,
            symbols=[1, 2, 3, 4],
            symbols_python=[],
            symbols_str='Symbols4',
        )
        engine._active_gen = engine.main()
        engine.terminal_prompt = next(engine._active_gen)
        engine.journal = Journal(state_factory=lambda: State([]))
        engine.proof_level = 0
        engine._place_dot = False
        engine._macro_depth = 0
        engine._closed_subproof = None
        engine._batch_mode = False
        engine._invalid_reason = None
        engine._current_transaction = None
        engine.generating = True
        engine._pending_step = PendingStep()
        engine._header_state = State([])
        engine.current_proof_state = []
        engine._header_state = engine.journal.get_current_state().copy()
        return cast(ProofEngine, engine)

    def test_live_commands_check_lean_after_each_command(self) -> None:
        repl = FakeLeanRepl()
        engine = self.make_engine(repl)

        engine.command(basic_tactics.rfl.__name__)
        engine.command(basic_tactics.rfl.__name__)

        assert len(repl.calls) == 2
        assert engine.current_proof_state is not None

    def test_batch_checks_lean_once_after_replay(self) -> None:
        repl = FakeLeanRepl()
        engine = self.make_engine(repl)

        engine.execute_batch([basic_tactics.rfl.__name__, basic_tactics.rfl.__name__])

        assert len(repl.calls) == 1
        assert engine.current_proof_state == []
        assert len(engine.current.commands_list) == 2
        self.assert_history_projection(engine)

    def test_commit_finalizes_pending_step_and_starts_a_fresh_one(self) -> None:
        engine = self.make_engine()
        engine.journal = Journal(state_factory=lambda: State([None]))
        current_state = engine.current
        engine.stage_lean_text('fill proof\n')
        engine.stage_grid_change(0, 4)
        engine.stage_elimination_change(1, 4, ('region', 'row'))

        engine.commit('fill 0 4', [])

        delta = next(iter(engine.journal))
        assert delta.user_commands == ['fill 0 4']
        assert delta.lean_code == 'fill proof\n'
        assert delta.grid_changes == {0: 4}
        assert delta.elimination_changes == {1: {4: ('region', 'row')}}
        assert engine.current is current_state
        self.assert_history_projection(engine)
        assert engine.pending_step.user_commands == ()
        assert engine.pending_step.lean_code == ''
        assert engine.pending_step.grid_changes == {}

    def test_journal_converts_pending_steps_to_deltas(self) -> None:
        journal = Journal(state_factory=lambda: State([None]))
        pending_step = (
            PendingStep()
            .with_user_command('fill 0 4')
            .with_lean_code('fill proof\n')
            .with_grid_change(0, 4)
        )

        journal.add(pending_step)

        delta = next(iter(journal))
        assert delta.user_commands == ['fill 0 4']
        assert delta.lean_code == 'fill proof\n'
        assert delta.grid_changes == {0: 4}
        assert journal.get_current_state().grid == [4]

    def test_pop_removes_delta_and_invalidates_current_state(self) -> None:
        prior_hypothesis = cast(Constraint, 'prior hypothesis')
        new_hypothesis = cast(Constraint, 'new hypothesis')
        initial_state = State(
            [None, 2],
            ['existing command'],
            'existing proof\n',
            defaultdict(dict, {
                0: {},
                1: {3: ('prior', 'row')},
            }),
            {'prior': prior_hypothesis},
        )
        journal = Journal(state_factory=lambda: initial_state)
        pending_step = PendingStep(
            user_commands=('new command',),
            lean_code='new proof\n',
            grid_changes={0: 4, 1: None},
            elimination_changes=defaultdict(dict, {
                0: {4: ('new', 'column')},
                1: {3: None},
            }),
            hypotheses_changes={
                'prior': None,
                'new': new_hypothesis,
            },
        )

        journal.add(pending_step)
        delta = journal.pop()

        assert delta.user_commands == ['new command']
        assert delta.lean_code == 'new proof\n'
        assert delta.grid_changes == {0: 4, 1: None}
        assert delta.elimination_changes == {0: {4: ('new', 'column')}, 1: {3: None}}
        assert delta.hypotheses_changes == {
            'prior': None,
            'new': new_hypothesis,
        }
        with pytest.raises(ValueError, match='unknown'):
            journal.get_current_state()
        assert len(journal) == 0

    def test_copy_preserves_history_and_state_independently(self) -> None:
        prior_hypothesis = cast(Constraint, 'prior hypothesis')
        new_hypothesis = cast(Constraint, 'new hypothesis')
        journal = Journal(
            state_factory=lambda: State(
                [None, None],
                hypotheses={'prior': prior_hypothesis},
            )
        )
        journal.add(
            PendingStep()
            .with_user_command('first')
            .with_lean_code('first proof\n')
            .with_grid_change(0, 4)
        )
        journal.add(
            PendingStep()
            .with_user_command('second')
            .with_lean_code('second proof\n')
            .with_grid_change(1, 3)
            .with_hypothesis_change('prior', None)
            .with_hypothesis_change('new', new_hypothesis)
        )
        journal.protected_steps = 1
        original_state = journal.get_current_state()

        copied = journal.copy()

        assert copied.get_current_state() is not original_state
        assert copied.get_current_state() == original_state
        assert copied.protected_steps == 1
        assert list(copied.commands()) == list(journal.commands())
        assert len(copied) == len(journal)

        popped_delta = copied.pop()

        with pytest.raises(ValueError, match='unknown'):
            copied.get_current_state()
        assert popped_delta.user_commands == ['second']
        assert 'prior' not in original_state.hypotheses
        assert original_state.grid == [4, 3]
        assert len(copied) == 1
        assert len(journal) == 2

    def test_successive_pops_restore_each_prior_delta_state(self) -> None:
        journal = Journal(state_factory=lambda: State([None]))
        journal.add(
            PendingStep()
            .with_user_command('first')
            .with_lean_code('first proof\n')
            .with_grid_change(0, 4)
        )
        journal.add(
            PendingStep()
            .with_user_command('second')
            .with_lean_code('second proof\n')
            .with_grid_change(0, None)
        )

        second_delta = journal.pop()

        assert second_delta.user_commands == ['second']
        with pytest.raises(ValueError, match='unknown'):
            journal.get_current_state()

        first_delta = journal.pop()

        assert first_delta.user_commands == ['first']
        with pytest.raises(ValueError, match='unknown'):
            journal.get_current_state()

    def test_pop_does_not_cross_protected_history(self) -> None:
        journal = Journal(state_factory=lambda: State([None]))
        journal.add(
            PendingStep()
            .with_user_command('protected')
            .with_lean_code('proof\n')
            .with_grid_change(0, 4)
        )
        journal.protected_steps = 1
        state_after_setup = journal.get_current_state().copy()

        with pytest.raises(ValueError, match='steps are protected'):
            journal.pop()

        assert journal.get_current_state() == state_after_setup
        assert len(journal) == 1

    def test_pending_step_staging_and_direct_mutation_require_generating(self) -> None:
        engine = self.make_engine()
        engine.stage_elimination_change(2, 3, ('region', 'row'))
        engine.stage_hypothesis_change('hyp', None)
        pending_before = engine.pending_step
        engine.generating = False

        with pytest.raises(RuntimeError, match='only be staged'):
            engine.stage_lean_text('invalid')
        with pytest.raises(RuntimeError, match='only be staged'):
            engine.stage_grid_change(0, 1)
        with pytest.raises(RuntimeError, match='only be staged'):
            engine.stage_elimination_change(0, 1, ('region', 'row'))
        with pytest.raises(RuntimeError, match='only be staged'):
            engine.stage_hypothesis_change('hyp', None)
        with pytest.raises(TypeError):
            engine.pending_step.grid_changes[0] = 1  # type: ignore[index]
        with pytest.raises(TypeError):
            engine.pending_step.elimination_changes[2][3] = None  # type: ignore[index]
        with pytest.raises(AttributeError):
            engine.pending_step.lean_code = 'invalid'  # type: ignore[misc]

        assert engine.pending_step == pending_before

    def test_batch_preserves_nested_subproof_journal_collapse(self) -> None:
        repl = FakeLeanRepl()
        engine = self.make_engine(repl)

        engine.execute_batch(
            [(f'{basic_tactics.have.__name__} lemma True', 10), (basic_tactics.rfl.__name__, 11)],
            'test.suko',
        )

        assert len(repl.calls) == 1
        assert len(engine.journal) == 1
        assert list(engine.journal.export_commands()) == ['have lemma True', 'rfl']
        self.assert_history_projection(engine)

    def test_subproof_pending_step_keeps_parent_changes_and_discards_local_changes(self) -> None:
        engine = self.make_engine()
        engine.journal = Journal(state_factory=lambda: State([None, None]))
        current_state = engine.current
        engine.stage_lean_text('have outer := by\n')
        engine.stage_grid_change(0, 1)

        with engine.subproof():
            engine.commit('have outer', [])
            engine.generating = True
            engine.stage_lean_text('have local := by\n')
            engine.stage_grid_change(1, 2)
            engine.commit('rfl', [])

        engine._collapse_closed_subproof()

        assert engine.current.grid == [1, None]
        assert engine.current.commands_list == ['have outer', 'rfl']
        assert engine.current.lean_file == 'have outer := by\nhave local := by\n'
        assert len(engine.journal) == 1
        delta = next(iter(engine.journal))
        assert delta.grid_changes == {0: 1}
        self.assert_history_projection(engine)

    def test_macro_subproof_restores_parent_changes_in_shared_pending_step(self) -> None:
        engine = self.make_engine()
        engine.stage_lean_text('outer\n')
        engine.stage_grid_change(0, 1)

        with engine.macro_execution():
            with engine.subproof():
                engine.stage_lean_text('child\n')
                engine.stage_grid_change(1, 2)

        assert engine.pending_step.lean_code == 'outer\nchild\n'
        assert engine.pending_step.grid_changes == {0: 1}

    def test_batch_collapses_closed_nested_frames_in_order(self) -> None:
        repl = FakeLeanRepl()
        engine = self.make_engine(repl)
        have = basic_tactics.have.__name__
        rfl = basic_tactics.rfl.__name__

        engine.execute_batch(
            [
                f'{have} outer True',
                f'{have} inner True',
                rfl,
                rfl,
            ]
        )

        assert len(repl.calls) == 1
        assert len(engine.journal) == 2
        assert [delta.user_commands for delta in engine.journal] == [
                [f'{have} outer True', f'{have} inner True', rfl],
                [rfl],
            ]

    def test_macro_composer_runs_scripted_child_without_prompting(self) -> None:
        engine = self.make_engine()

        def parent_flow():
            child = yield 'supply a child command'
            yield from child

        composed = engine.compose_macro(parent_flow(), [basic_tactics.rfl(engine)])

        assert list(composed) == []
        assert 'rfl' in engine.pending_step.lean_code
        assert engine._macro_depth == 0

    def test_batch_final_lean_error_has_replay_context(self) -> None:
        repl = FakeLeanRepl(RuntimeError('invalid Lean document'))
        engine = self.make_engine(repl)

        with pytest.raises(RuntimeError, match='invalid Lean document') as raised:
            engine.execute_batch([('rfl', 19)], 'test.suko')

        assert len(repl.calls) == 1
        assert 'test.suko' in '\n'.join(raised.value.__notes__)
        assert not getattr(engine, '_batch_mode')
        self.assert_history_projection(engine)

    def test_batch_maps_lean_diagnostics_to_replay_line(self) -> None:
        diagnostic = LeanDiagnostic('invalid tactic', 1, start_line=0, start_character=0)
        repl = FakeLeanRepl(LeanCheckError([diagnostic]))
        engine = self.make_engine(repl)

        with pytest.raises(LeanCheckError) as raised:
            engine.execute_batch([('rfl', 29)], 'test.suko')

        assert 'test.suko:29:' in '\n'.join(raised.value.__notes__)
        self.assert_history_projection(engine)

    def test_undo_rebuilds_generator_and_replays_remaining_history(self) -> None:
        repl = FakeLeanRepl()
        engine = self.make_engine(repl)
        command = basic_tactics.rfl.__name__
        current_state = engine.current

        engine.command(command)
        engine.command(command)
        engine.undo()

        assert len(engine.current.commands_list) == 1
        assert list(engine.journal.export_commands()) == [command]
        assert len(repl.calls) == 3
        assert engine.current_proof_state == []
        self.assert_history_projection(engine)

        engine.undo()
        assert engine.current.commands_list == []
        assert len(engine.journal) == 0
        assert engine.current_proof_state == []
        self.assert_history_projection(engine)

    def test_failed_live_check_rolls_back_and_recovers_command_flow(self) -> None:
        class FailOnceLeanRepl(FakeLeanRepl):
            def check_code(self, full_text: str) -> LeanCheckResult:
                self.calls.append(full_text)
                if self.error is not None:
                    error = self.error
                    self.error = None
                    raise error
                return LeanCheckResult([], [])

        repl = FailOnceLeanRepl(RuntimeError('invalid Lean document'))
        engine = self.make_engine(repl)
        current_state = engine.current

        with pytest.raises(RuntimeError, match='invalid Lean document'):
            engine.command(basic_tactics.rfl.__name__)

        assert engine.current.commands_list == []
        assert engine.pending_step.lean_code == ''
        assert engine._invalid_reason is None
        assert engine.current == current_state
        self.assert_history_projection(engine)
        assert len(repl.calls) == 2
        engine.command(basic_tactics.rfl.__name__)
        assert engine.current.commands_list == ['rfl']
        self.assert_history_projection(engine)
