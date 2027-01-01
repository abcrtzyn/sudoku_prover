import unittest
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import patch

from sudoku_prover_app.core.core_types import LeanCheckError
from sudoku_prover_app.core.lean_repl import LeanLspRepl


class FakeSfc:
    def __init__(self, goal=None, diagnostics=None) -> None:
        self.goal = goal
        self.diagnostics = diagnostics or []
        self.documents: list[str] = []
        self.opened = False

    def update_file_content(self, text: str) -> None:
        self.documents.append(text)

    def get_goal(self, line: int, column: int):
        return self.goal

    def get_diagnostics(self):
        return SimpleNamespace(diagnostics=self.diagnostics)

    def open_file(self) -> None:
        self.opened = True


class LeanLspReplTests(unittest.TestCase):
    def test_check_code_returns_goals_and_ignores_unsolved_and_incomplete_diagnostics(self) -> None:
        repl = LeanLspRepl(Path('/tmp/project'))
        sfc = FakeSfc(
            goal={'goals': ['⊢ True']},
            diagnostics=[
                {
                    'message': 'unsolved',
                    'severity': 1,
                    'leanTags': [1],
                    'range': {'start': {'line': 2, 'character': 3}},
                },
                {
                    'message': 'unexpected end of input',
                    'severity': 1,
                    'range': {'start': {'line': 3, 'character': 0}},
                },
                {
                    'message': 'hint',
                    'severity': 3,
                    'range': {'start': {'line': 4, 'character': 2}},
                },
            ],
        )
        repl._sfc = sfc

        result = repl.check_code('import Test\n\n')

        self.assertEqual(result.goals, ['⊢ True'])
        self.assertEqual(len(result.diagnostics), 1)
        self.assertEqual(result.diagnostics[0].message, 'hint')
        self.assertEqual(sfc.documents, ['import Test\n\n'])

    def test_check_code_raises_typed_error_for_severity_one_diagnostics(self) -> None:
        repl = LeanLspRepl(Path('/tmp/project'))
        repl._sfc = FakeSfc(
            diagnostics=[
                {
                    'message': 'invalid tactic',
                    'severity': 1,
                    'range': {'start': {'line': 7, 'character': 4}},
                },
            ],
        )

        with self.assertRaises(LeanCheckError) as raised:
            repl.check_code('bad tactic')

        self.assertEqual(len(raised.exception.diagnostics), 1)
        self.assertEqual(raised.exception.diagnostics[0].start_line, 7)
        self.assertEqual(raised.exception.diagnostics[0].start_character, 4)

    def test_open_and_close_manage_temporary_file_client(self) -> None:
        repl = LeanLspRepl(Path('/tmp/project'))
        sfc = FakeSfc()
        client = SimpleNamespace(
            create_file_client=lambda relative_path: sfc,
            close=lambda: None,
        )

        with (
            patch(
                'sudoku_prover_app.core.lean_repl.get_temp_file',
                return_value='/tmp/project/.lean_temp/test.lean',
            ),
            patch(
                'sudoku_prover_app.core.lean_repl.lc.LeanLSPClient',
                return_value=client,
            ),
            patch(
                'sudoku_prover_app.core.lean_repl.clear_temp_file',
            ) as clear_temp_file,
        ):
            opened = repl.open()
            repl.close()

        self.assertIs(opened, repl)
        self.assertTrue(sfc.opened)
        clear_temp_file.assert_called_once_with(
            Path('/tmp/project'),
            '/tmp/project/.lean_temp/test.lean',
        )


if __name__ == '__main__':
    unittest.main()
