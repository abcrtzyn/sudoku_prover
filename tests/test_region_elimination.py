import unittest
from types import SimpleNamespace

from sudoku_prover_app.core.constraint_registry import Constraint, constraint_registry
from sudoku_prover_app.core.journal import PendingStep
from sudoku_prover_app.tactics.basic_tactics import UniqueSet, region_eliminate


class RegionEliminationTests(unittest.TestCase):
    def make_region(self, name: str, cells: set[int], order: int) -> UniqueSet:
        constraint = constraint_registry.parse(
            name,
            f'UniqueSet f {{{", ".join(map(str, sorted(cells)))}}}',
            order,
        )
        self.assertIsInstance(constraint, UniqueSet)
        return constraint

    def make_engine(
        self,
        hypotheses: list[Constraint],
        puzzle_constraints: list[Constraint],
    ):
        return SimpleNamespace(
            current=SimpleNamespace(hypotheses={'UniqueSet': hypotheses}),
            puzzle=SimpleNamespace(constraints_by_kind={'UniqueSet': puzzle_constraints}),
            pending_step=PendingStep(),
        )

    def test_stages_eliminations_for_other_cells_in_each_unique_region(self) -> None:
        engine = self.make_engine(
            [self.make_region('row', {0, 1, 2}, 0)],
            [self.make_region('column', {2, 3, 5}, 1)],
        )

        region_eliminate(engine, 2, 'A')

        self.assertEqual(
            engine.pending_step.elimination_changes,
            {
                0: {'A': ('digit_in_region', (2, 'row', 'c2'))},
                1: {'A': ('digit_in_region', (2, 'row', 'c2'))},
                3: {'A': ('digit_in_region', (2, 'column', 'c2'))},
                5: {'A': ('digit_in_region', (2, 'column', 'c2'))},
            },
        )

    def test_malformed_unique_set_is_reported(self) -> None:
        with self.assertRaisesRegex(ValueError, 'cell numbers'):
            constraint_registry.parse('row', 'UniqueSet f {0, x}', 0)


if __name__ == '__main__':
    unittest.main()
