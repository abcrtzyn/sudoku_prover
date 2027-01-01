import unittest
from types import SimpleNamespace

from sudoku_prover_app.core.constraint_registry import Constraint, constraint_registry
from sudoku_prover_app.core.journal import PendingStep
from sudoku_prover_app.tactics.basic_tactics import GivenDigit, UniqueSet


class RegionEliminationTests(unittest.TestCase):
    def make_region(self, cells: set[int]) -> UniqueSet:
        constraint = constraint_registry.parse_constraint(
            'row',
            f'UniqueSet f {{{", ".join(map(str, sorted(cells)))}}}',
        )
        self.assertIsInstance(constraint, UniqueSet)
        return constraint

    def test_stages_eliminations_for_other_cells_in_each_unique_region(self) -> None:
        region = self.make_region({0, 1, 2})
        given = GivenDigit('f 0 = A', 0, 'A')
        engine = SimpleNamespace(
            puzzle=SimpleNamespace(
                qualified_constraints=lambda: iter([
                    ('given0', given),
                    ('row1', region),
                ]),
                symbols=['A', 'B', 'C', 'D'],
            ),
            pending_step=PendingStep(),
        )
        engine.stage_elimination_change = (
            lambda cell, digit, reason: setattr(
                engine,
                'pending_step',
                engine.pending_step.with_elimination_change(cell, digit, reason),
            )
        )
        engine.stage_hypothesis_change = (
            lambda name, constraint: setattr(
                engine,
                'pending_step',
                engine.pending_step.with_hypothesis_change(name, constraint),
            )
        )

        region.initialize(engine, 'row1')

        self.assertEqual(
            engine.pending_step.elimination_changes,
            {
                1: {'A': ('digit_in_region', ('P.row1', 'P.given0'))},
                2: {'A': ('digit_in_region', ('P.row1', 'P.given0'))},
            },
        )

    def test_malformed_unique_set_is_reported(self) -> None:
        with self.assertRaisesRegex(ValueError, 'cell numbers'):
            constraint_registry.parse_constraint('row', 'UniqueSet f {0, x}')


if __name__ == '__main__':
    unittest.main()
