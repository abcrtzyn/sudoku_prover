import unittest
from types import SimpleNamespace
from typing import Any, Dict, List, Tuple, cast

from sudoku_prover_app.core.journal import Journal, State
from sudoku_prover_app.core.proof_engine import ProofEngine
from sudoku_prover_app.tactics import basic_tactics


class FakeLeanRepl:
    def __init__(self, error: Exception | None = None):
        self.calls: List[str] = []
        self.error = error

    def check_code(self, full_text: str) -> Tuple[List[str], List[Dict[str, Any]]]:
        self.calls.append(full_text)
        if self.error is not None:
            raise self.error
        return [], []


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
        engine.no_commit_flag = 0
        engine.close_subproof = None
        engine._batch_mode = False
        engine.generating = True
        engine.prepared_text = ''
        engine.prepared_grid_changes = {}
        engine.prepared_elimination_changes = {}
        engine.prepared_hypotheses_changes = {}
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

if __name__ == '__main__':
    unittest.main()
