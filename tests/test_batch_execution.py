import unittest
from types import SimpleNamespace
from typing import Any, List, cast

from sudoku_prover_app.core.journal import Journal, State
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


class BatchExecutionTests(unittest.TestCase):
    def make_engine(self, repl: FakeLeanRepl | None = None) -> ProofEngine:
        engine = cast(Any, ProofEngine.__new__(ProofEngine))
        fake_repl = repl or FakeLeanRepl()
        engine.repl = fake_repl
        engine.puzzle = SimpleNamespace(cell_count=0, symbols='Symbols4', symbols_python=[])
        engine._active_gen = engine.main()
        engine.terminal_prompt = next(engine._active_gen)
        engine.journal = Journal(None)
        engine.current = State([])
        engine.proof_level = 0
        engine._place_dot = False
        engine._macro_depth = 0
        engine._closed_subproofs = []
        engine._batch_mode = False
        engine._invalid_reason = None
        engine._current_transaction = None
        engine.generating = True
        engine.prepared_text = ''
        engine.prepared_grid_changes = {}
        engine.prepared_elimination_changes = {}
        engine.prepared_hypotheses_changes = {}
        engine._setup_state = engine.current.copy()
        engine._setup_journal = engine.journal.copy()
        return cast(ProofEngine, engine)

    def test_live_commands_check_lean_after_each_command(self) -> None:
        repl = FakeLeanRepl()
        engine = self.make_engine(repl)

        engine.command(basic_tactics.rfl.__name__)
        engine.command(basic_tactics.rfl.__name__)

        self.assertEqual(len(repl.calls), 2)
        self.assertIsNotNone(engine.current.proof_state)

    def test_batch_checks_lean_once_after_replay(self) -> None:
        repl = FakeLeanRepl()
        engine = self.make_engine(repl)

        engine.execute_batch([basic_tactics.rfl.__name__, basic_tactics.rfl.__name__])

        self.assertEqual(len(repl.calls), 1)
        self.assertEqual(engine.current.proof_state, [])
        self.assertEqual(len(engine.current.commands_list), 2)

    def test_batch_preserves_nested_subproof_journal_collapse(self) -> None:
        repl = FakeLeanRepl()
        engine = self.make_engine(repl)

        engine.execute_batch(
            [(f'{basic_tactics.have.__name__} lemma True', 10), (basic_tactics.rfl.__name__, 11)],
            'test.suko',
        )

        self.assertEqual(len(repl.calls), 1)
        self.assertEqual(len(engine.journal), 1)
        self.assertEqual(list(engine.journal.export_commands()), ['have lemma True', 'rfl'])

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

        self.assertEqual(len(repl.calls), 1)
        self.assertEqual(len(engine.journal), 2)
        self.assertEqual(
            [delta.user_commands for delta in engine.journal],
            [
                [f'{have} outer True', f'{have} inner True', rfl],
                [rfl],
            ],
        )

    def test_macro_composer_runs_scripted_child_without_prompting(self) -> None:
        engine = self.make_engine()

        def parent_flow():
            child = yield 'supply a child command'
            yield from child

        composed = engine.compose_macro(parent_flow(), [basic_tactics.rfl(engine)])

        self.assertEqual(list(composed), [])
        self.assertIn('rfl', engine.prepared_text)
        self.assertEqual(engine._macro_depth, 0)

    def test_batch_reports_command_source_and_skips_final_check(self) -> None:
        repl = FakeLeanRepl()
        engine = self.make_engine(repl)

        with self.assertRaisesRegex(ValueError, 'Command did not execute') as raised:
            engine.execute_batch([('unknown-command', 17)], 'test.suko')

        self.assertEqual(repl.calls, [])
        self.assertIn('test.suko:17 produced this error.', raised.exception.__notes__)
        self.assertFalse(getattr(engine, '_batch_mode'))

    def test_batch_final_lean_error_has_replay_context(self) -> None:
        repl = FakeLeanRepl(RuntimeError('invalid Lean document'))
        engine = self.make_engine(repl)

        with self.assertRaisesRegex(RuntimeError, 'invalid Lean document') as raised:
            engine.execute_batch([('rfl', 19)], 'test.suko')

        self.assertEqual(len(repl.calls), 1)
        self.assertIn('test.suko', '\n'.join(raised.exception.__notes__))
        self.assertFalse(getattr(engine, '_batch_mode'))

    def test_batch_maps_lean_diagnostics_to_replay_line(self) -> None:
        diagnostic = LeanDiagnostic('invalid tactic', 1, start_line=0, start_character=0)
        repl = FakeLeanRepl(LeanCheckError([diagnostic]))
        engine = self.make_engine(repl)

        with self.assertRaises(LeanCheckError) as raised:
            engine.execute_batch([('rfl', 29)], 'test.suko')

        self.assertIn('test.suko:29:', '\n'.join(raised.exception.__notes__))

    def test_undo_rebuilds_generator_and_replays_remaining_history(self) -> None:
        repl = FakeLeanRepl()
        engine = self.make_engine(repl)
        command = basic_tactics.rfl.__name__

        engine.command(command)
        engine.command(command)
        engine.undo()

        self.assertEqual(len(engine.current.commands_list), 1)
        self.assertEqual(list(engine.journal.export_commands()), [command])
        self.assertEqual(len(repl.calls), 3)

        engine.undo()
        self.assertEqual(engine.current.commands_list, [])
        self.assertEqual(len(engine.journal), 0)

    def test_failed_live_check_rolls_back_and_recovers_command_flow(self) -> None:
        repl = FakeLeanRepl(RuntimeError('invalid Lean document'))
        engine = self.make_engine(repl)

        with self.assertRaisesRegex(RuntimeError, 'invalid Lean document'):
            engine.command(basic_tactics.rfl.__name__)

        self.assertEqual(engine.current.commands_list, [])
        self.assertEqual(engine.prepared_text, '')
        self.assertIsNone(engine._invalid_reason)
        repl.error = None
        engine.command(basic_tactics.rfl.__name__)
        self.assertEqual(engine.current.commands_list, ['rfl'])

if __name__ == '__main__':
    unittest.main()
