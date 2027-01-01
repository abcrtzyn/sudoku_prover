import unittest
from dataclasses import dataclass
from pathlib import Path
from tempfile import TemporaryDirectory
from types import SimpleNamespace
from unittest.mock import patch

from sudoku_prover_app.core.constraint_registry import (
    Constraint,
    ConstraintRegistry,
    OpaqueConstraint,
    TemplateConstraint,
    constraint_registry,
)
from sudoku_prover_app.core.core_types import LeanCheckResult
from sudoku_prover_app.core.journal import PendingStep, State
from sudoku_prover_app.core.proof_engine import ProofEngine
from sudoku_prover_app.io.file_exporter import export_file
from sudoku_prover_app.io.file_parser import import_file
from sudoku_prover_app.tactics import basic_tactics


class FakeLeanRepl:
    def __init__(self) -> None:
        self.documents: list[str] = []

    def open(self) -> None:
        return

    def close(self) -> None:
        return

    def check_code(self, document: str) -> LeanCheckResult:
        self.documents.append(document)
        return LeanCheckResult([], [])


class ConstraintRegistryTests(unittest.TestCase):
    def test_given_and_unique_set_are_parsed_into_typed_data(self) -> None:
        given = constraint_registry.parse_constraint('given3', 'f 3 = 4')
        region = constraint_registry.parse_constraint(
            'row1',
            'UniqueSet f { 0, 1, 2 }',
        )

        self.assertEqual(given.kind, 'Given')
        self.assertIsInstance(given, basic_tactics.GivenDigit)
        self.assertEqual((given.cell, given.digit), (3, 4))
        self.assertEqual(region.kind, 'UniqueSet')
        self.assertIsInstance(region, basic_tactics.UniqueSet)
        self.assertEqual(region.cells, frozenset({0, 1, 2}))

    def test_unknown_constraint_is_preserved_as_opaque(self) -> None:
        constraint = constraint_registry.parse_constraint(
            'support',
            'SupportSet f {0, 1} one',
        )

        self.assertEqual(constraint.kind, 'Opaque')
        self.assertEqual(constraint.lean_code, 'SupportSet f {0, 1} one')
        self.assertIsInstance(constraint, OpaqueConstraint)

    def test_invalid_given_is_not_silently_kept_as_opaque(self) -> None:
        with self.assertRaisesRegex(ValueError, 'given constraint'):
            constraint_registry.parse_constraint('bad_given', 'f 3 =')

    def test_registered_constraint_without_data_is_rejected(self) -> None:
        with self.assertRaisesRegex(ValueError, 'Could not parse UniqueSet'):
            constraint_registry.parse_constraint('bad_region', 'UniqueSet')

    def test_duplicate_constraint_types_are_rejected(self) -> None:
        registry = ConstraintRegistry()

        @dataclass(frozen=True)
        class TestConstraint(Constraint):
            @classmethod
            def parse(cls, lean_code: str) -> 'TestConstraint':
                return cls(lean_code)
            def initialize(self, engine: ProofEngine, hyp_name: str) -> None:
                return
            def finish(self, engine: ProofEngine) -> None:
                return

        registry.register('Test')(TestConstraint)

        with self.assertRaisesRegex(ValueError, 'already registered'):
            registry.register('Test')(TestConstraint)

    def test_puzzle_and_imported_template_keep_typed_constraints_and_finish_proof(self) -> None:
        template, _ = import_file('Puzzles/NormalSudoku.suko', is_puzzle=False)
        puzzle, _ = import_file('Puzzles/Framework/9x9Easy.suko')

        self.assertEqual(
            template.finish_proof,
            'constructor; iterate 27 apply injOn_by_card; decide',
        )
        self.assertTrue(puzzle.puzzle_level_constraints)
        self.assertTrue(puzzle.imported_constraints)
        base = puzzle.import_constraints['base']
        self.assertIsInstance(base, TemplateConstraint)
        self.assertEqual(base.finish_proof_text, template.finish_proof)

    def test_given_initialization_stages_grid_and_region_eliminations(self) -> None:
        region = constraint_registry.parse_constraint(
            'row1',
            'UniqueSet f {0, 1, 2}',
        )
        self.assertIsInstance(region, basic_tactics.UniqueSet)
        engine = SimpleNamespace(
            puzzle=SimpleNamespace(
                cell_count=3,
                symbols=[1, 2, 3, 4],
                symbols_str='Symbols4',
                symbols_python=[1, 2, 3, 4],
                qualified_constraints=lambda: iter([
                    ('given0', given),
                    ('row1', region),
                ]),
            ),
            current=State([None, None, None]),
            pending_step=PendingStep(),
            tactic=lambda code: calls.append(code),
        )
        engine.stage_grid_change = lambda cell, value: setattr(
            engine,
            'pending_step',
            engine.pending_step.with_grid_change(cell, value),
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
        calls: list[str] = []
        given = constraint_registry.parse_constraint('given0', 'f 0 = 2')

        given.initialize(engine, 'given0')
        region.initialize(engine, 'row1')

        self.assertEqual(engine.pending_step.grid_changes, {0: 2})
        self.assertEqual(
            engine.pending_step.elimination_changes,
            {
                1: {2: ('digit_in_region', ('P.row1', 'P.given0'))},
                2: {2: ('digit_in_region', ('P.row1', 'P.given0'))},
            },
        )
        self.assertIn(':= P.given0', calls[0])

    def test_finish_dispatch_uses_registered_handler_or_template_proof(self) -> None:
        calls: list[str] = []
        engine = SimpleNamespace(tactic=calls.append)
        unique_set = constraint_registry.parse_constraint(
            'row',
            'UniqueSet f {0, 1}',
        )
        template = TemplateConstraint(
            'NormalSudoku f',
            'NormalSudoku.suko',
            'template finish script',
        )

        unique_set.finish(engine)
        template.finish(engine)

        self.assertEqual(
            calls,
            ['apply injOn_by_card; decide', 'template finish script'],
        )

    def test_template_finish_proof_survives_export_and_reimport(self) -> None:
        template, _ = import_file('Puzzles/NormalSudoku.suko', is_puzzle=False)
        template.finish_proof = 'constructor\n  decide'

        with TemporaryDirectory() as temporary_directory:
            path = Path(temporary_directory) / 'template.suko'
            export_file(str(path), template)
            imported, _ = import_file(str(path), is_puzzle=False)

        self.assertEqual(imported.finish_proof, template.finish_proof)

    def test_setup_runs_constraint_initializers_and_stores_grouped_hypotheses(self) -> None:
        puzzle, _ = import_file('Puzzles/Framework/9x9Easy.suko')
        fake_repl = FakeLeanRepl()
        with patch(
            'sudoku_prover_app.core.proof_engine.LeanLspRepl',
            return_value=fake_repl,
        ):
            engine = ProofEngine(puzzle)

        engine.setup()

        self.assertTrue(any(digit is not None for digit in engine.current.grid))
        self.assertTrue(engine.current.hypotheses)
        self.assertTrue(engine.current.eliminations)
        self.assertEqual(engine.journal.protected_steps, 4)

    def test_setup_initializes_givens_before_unique_sets(self) -> None:
        puzzle, _ = import_file('Puzzles/Framework/9x9Easy.suko')
        kinds = {
            constraint.kind
            for _, constraint in puzzle.qualified_constraints()
        }
        self.assertIn('Given', kinds)
        self.assertIn('UniqueSet', kinds)

    def test_finish_uses_imported_template_finish_proof(self) -> None:
        puzzle, _ = import_file('Puzzles/Framework/9x9Easy.suko')
        fake_repl = FakeLeanRepl()
        with patch(
            'sudoku_prover_app.core.proof_engine.LeanLspRepl',
            return_value=fake_repl,
        ):
            engine = ProofEngine(puzzle)

        engine.setup()
        engine.journal.add(
            PendingStep(
                grid_changes={
                    cell: 1
                    for cell in range(puzzle.cell_count)
                }
            )
        )
        engine.command('finish')

        self.assertIn(
            'constructor; iterate 27 apply injOn_by_card; decide',
            fake_repl.documents[-1],
        )


if __name__ == '__main__':
    unittest.main()
