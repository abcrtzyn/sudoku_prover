import unittest
from types import SimpleNamespace
from typing import Any, cast

from sudoku_prover_app.core.argument_parser import ArgumentSpec, parse_args
from sudoku_prover_app.core.journal import Delta, Journal, State
from sudoku_prover_app.core.tactic_registry import CommandRegistry


class ArgumentParserTests(unittest.TestCase):
    def setUp(self) -> None:
        self.engine = SimpleNamespace(
            puzzle=SimpleNamespace(cell_count=16, symbols_python=[1, 2, 3, 4])
        )

    def test_required_arguments_report_missing_invalid_and_extra_values(self) -> None:
        with self.assertRaisesRegex(ValueError, 'missing argument'):
            parse_args(self.engine, '', ['cell'])
        with self.assertRaisesRegex(ValueError, 'must be an integer'):
            parse_args(self.engine, 'north', ['cell'])
        with self.assertRaisesRegex(ValueError, 'too many arguments'):
            parse_args(self.engine, '3 extra', ['cell'])

    def test_optional_and_variadic_arguments(self) -> None:
        optional = [ArgumentSpec('term', optional=True)]
        variadic = [ArgumentSpec('symbol', variadic=True)]

        self.assertEqual(parse_args(self.engine, '', optional), [])
        self.assertEqual(parse_args(self.engine, '1 4', variadic), [[1, 4]])

    def test_remainder_preserves_expression_spacing(self) -> None:
        self.assertEqual(
            parse_args(self.engine, 'claim f  3 = 4', ['term', 'line']),
            ['claim', 'f  3 = 4'],
        )


class RegistryTests(unittest.TestCase):
    def test_duplicate_registration_and_signature_mismatch_are_rejected(self) -> None:
        registry = CommandRegistry()
        def no_args(_engine: object) -> None:
            return None

        valid = cast(Any, no_args)
        valid._is_command_flow = True
        registry.register('valid', [])(valid)

        def duplicate_command(_engine: object) -> None:
            return None

        duplicate = cast(Any, duplicate_command)
        duplicate._is_command_flow = True
        with self.assertRaisesRegex(ValueError, 'already registered'):
            registry.register('valid', [])(duplicate)

        def mismatch_command(_engine: object) -> None:
            return None

        mismatch = cast(Any, mismatch_command)
        mismatch._is_command_flow = True
        with self.assertRaisesRegex(TypeError, 'parameters'):
            registry.register('mismatch', ['cell'])(mismatch)


class JournalCursorTests(unittest.TestCase):
    def test_truncate_with_state_discards_history_and_uses_known_state(self) -> None:
        journal = Journal(
            [
                Delta(['first'], 'first proof\n', {}, {}, {}),
                Delta(['second'], 'second proof\n', {}, {}, {}),
            ],
            state_factory=lambda: State([None]),
        )
        known_state = State([4], ['before subproof'], 'known proof\n')

        journal.truncate_with_state(1, known_state)

        self.assertEqual(len(journal), 1)
        self.assertEqual(list(journal.commands()), ['first'])
        self.assertIs(journal.get_current_state(), known_state)
        self.assertEqual(journal.get_current_state().grid, [4])
        self.assertEqual(journal.get_current_state().lean_file, 'known proof\n')

    def test_truncate_with_state_rejects_protected_and_out_of_range_indices(self) -> None:
        journal = Journal(
            [Delta(['protected'], '', {}, {}, {})],
            protected_steps=1,
            state_factory=lambda: State([]),
        )
        known_state = State([])

        with self.assertRaisesRegex(ValueError, 'outside active, unprotected history'):
            journal.truncate_with_state(0, known_state)
        with self.assertRaisesRegex(ValueError, 'outside active, unprotected history'):
            journal.truncate_with_state(2, known_state)

        self.assertEqual(len(journal), 1)

    def test_commands_between_returns_commands_through_history_end(self) -> None:
        journal = Journal(
            [
                Delta(['first'], '', {}, {}, {}),
                Delta(['second', 'also second'], '', {}, {}, {}),
            ],
            state_factory=lambda: State([]),
        )

        self.assertEqual(
            journal.commands_between(1),
            ['second', 'also second'],
        )

    def test_journal_replays_current_state_when_position_changes_and_branches(self) -> None:
        journal = Journal(state_factory=lambda: State([None, None]))
        first = Delta(
            ['set first'],
            'first proof\n',
            {0: 1},
            {1: {3: ('region', 'row')}},
            {'region': 'first'},
        )
        second = Delta(
            ['set second'],
            'second proof\n',
            {1: 2},
            {1: {3: None}},
            {'region': 'second'},
        )

        journal.add(first, ['goal'])
        journal.add(second, [])
        current = journal.get_current_state()
        self.assertEqual(current.grid, [1, 2])
        self.assertEqual(current.hypotheses, {'region': 'second'})

        journal.restore_position(1)

        self.assertEqual(journal.position, 1)
        self.assertIs(journal.get_current_state(), current)
        self.assertEqual(current.grid, [1, None])
        self.assertEqual(
            current.eliminations,
            {1: {3: ('region', 'row')}},
        )
        self.assertEqual(current.hypotheses, {'region': 'first'})
        self.assertEqual(current.commands_list, ['set first'])
        self.assertEqual(current.lean_file, 'first proof\n')
        self.assertIsNone(current.proof_state)

        with self.assertRaisesRegex(IndexError, 'out of range'):
            journal.add(Delta(['invalid'], '', {2: 9}, {}, {}))
        journal.restore_position(2)
        self.assertEqual(current.grid, [1, 2])
        journal.restore_position(1)

        branch = Delta(['branch'], 'branch proof\n', {1: 4}, {}, {})
        journal.add(branch, [])

        self.assertEqual(journal.position, 2)
        self.assertEqual(list(journal.commands()), ['set first', 'branch'])
        self.assertEqual(current.grid, [1, 4])
        self.assertEqual(current.lean_file, 'first proof\nbranch proof\n')
        self.assertEqual(len(list(journal.export_commands())), 2)

    def test_journal_history_and_protected_boundaries_are_instance_owned(self) -> None:
        delta = Delta(['one'], '', {}, {}, {})
        protected = Journal([delta], protected_steps=1)
        independent = Journal()

        with self.assertRaisesRegex(ValueError, 'protected'):
            protected.pop()
        with self.assertRaisesRegex(ValueError, 'protected history'):
            protected.restore_position(0)
        self.assertEqual(protected.protected_steps, 1)
        self.assertEqual(protected.position, 1)
        self.assertEqual(independent.protected_steps, 0)
        self.assertEqual(len(independent), 0)


if __name__ == '__main__':
    unittest.main()
