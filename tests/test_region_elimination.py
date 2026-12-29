import unittest
from types import SimpleNamespace

from sudoku_prover_app.tactics.basic_tactics import region_eliminate


class RegionEliminationTests(unittest.TestCase):
    def make_engine(self, hypotheses: dict[str, str], constraints: list[tuple[str, str]]):
        return SimpleNamespace(
            current=SimpleNamespace(hypotheses=hypotheses),
            puzzle=SimpleNamespace(qualified_constraints=lambda: iter(constraints)),
            prepared_elimination_changes={},
        )

    def test_stages_eliminations_for_other_cells_in_each_unique_region(self) -> None:
        engine = self.make_engine(
            {
                'row': 'UniqueSet f { 0, 1, 2 }',
                'note': 'SomeOtherConstraint f { 2, 4 }',
            },
            [('column', 'UniqueSet f {2, 3, 5}')],
        )

        region_eliminate(engine, 2, 'A')

        self.assertEqual(
            engine.prepared_elimination_changes,
            {
                0: {'A': ('digit_in_region', (2, 'row', 'h'))},
                1: {'A': ('digit_in_region', (2, 'row', 'h'))},
                3: {'A': ('digit_in_region', (2, 'column', 'h'))},
                5: {'A': ('digit_in_region', (2, 'column', 'h'))},
            },
        )

    def test_malformed_unique_set_is_reported(self) -> None:
        engine = self.make_engine({}, [('row', 'UniqueSet f {0, x}')])

        with self.assertRaisesRegex(ValueError, 'cell numbers'):
            region_eliminate(engine, 0, 1)


if __name__ == '__main__':
    unittest.main()
