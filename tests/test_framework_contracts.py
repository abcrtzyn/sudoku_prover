import unittest
from types import SimpleNamespace
from typing import Any, cast

from sudoku_prover_app.core.constraint_registry import Constraint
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


class ReversibleJournalTests(unittest.TestCase):
    def test_delta_inverse_restores_replaced_and_removed_state(self) -> None:
        original_region = Constraint(
            'region',
            'UniqueSet',
            'UniqueSet f {0, 1}',
            frozenset({0, 1}),
            'P.region',
            0,
        )
        new_region = Constraint(
            'new_region',
            'UniqueSet',
            'UniqueSet f {2, 3}',
            frozenset({2, 3}),
            'P.new_region',
            1,
        )
        before = State(
            [1, None],
            eliminations={0: {2: ('region', 'row1')}},
            hypotheses={'UniqueSet': [original_region]},
        )
        delta = Delta(
            ['change'],
            'Lean text\n',
            {0: 3, 1: 4},
            {0: {2: None, 4: ('locked', 'pair')}},
            {'region': None, 'new_region': new_region},
            before.copy(),
        )
        current = before.copy()
        current.add_delta(delta, [])

        current.add_delta(delta.inverse())

        self.assertEqual(current.grid, before.grid)
        self.assertEqual(current.eliminations, before.eliminations)
        self.assertEqual(current.hypotheses, before.hypotheses)

    def test_journal_history_and_protected_boundaries_are_instance_owned(self) -> None:
        delta = Delta(['one'], '', {}, {}, {})
        protected = Journal([delta], protected_steps=1)
        independent = Journal()

        with self.assertRaisesRegex(ValueError, 'protected'):
            protected.pop()
        self.assertEqual(protected.protected_steps, 1)
        self.assertEqual(independent.protected_steps, 0)
        self.assertEqual(len(independent), 0)


if __name__ == '__main__':
    unittest.main()
