import unittest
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
from sudoku_prover_app.core.journal import Delta, PendingStep, State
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
        given = constraint_registry.parse('given3', 'f 3 = 4', 0)
        region = constraint_registry.parse('row1', 'UniqueSet f { 0, 1, 2 }', 1)

        self.assertEqual(given.kind, 'Given')
        self.assertIsInstance(given, basic_tactics.Given)
        self.assertEqual(given.data, basic_tactics.GivenData(3, 4))
        self.assertFalse(given.in_hypotheses)
        self.assertEqual(region.kind, 'UniqueSet')
        self.assertIsInstance(region, basic_tactics.UniqueSet)
        self.assertEqual(region.data, basic_tactics.UniqueSetData(frozenset({0, 1, 2})))
        self.assertTrue(region.in_hypotheses)

    def test_unknown_constraint_is_preserved_as_opaque(self) -> None:
        constraint = constraint_registry.parse('support', 'SupportSet f {0, 1} one', 2)

        self.assertEqual(constraint.kind, 'SupportSet')
        self.assertEqual(constraint.lean_code, 'SupportSet f {0, 1} one')
        self.assertTrue(constraint.opaque)
        self.assertIsInstance(constraint, OpaqueConstraint)

    def test_invalid_given_is_not_silently_kept_as_opaque(self) -> None:
        with self.assertRaisesRegex(ValueError, 'given constraint'):
            constraint_registry.parse('bad_given', 'f 3 =', 0)

    def test_registered_constraint_without_data_is_rejected(self) -> None:
        with self.assertRaisesRegex(ValueError, 'has no data'):
            constraint_registry.parse('bad_region', 'UniqueSet', 0)

    def test_duplicate_constraint_types_are_rejected(self) -> None:
        registry = ConstraintRegistry()

        class TestConstraint(Constraint):
            constraint_kind = 'Test'

        registry.register(TestConstraint)

        with self.assertRaisesRegex(ValueError, 'already registered'):
            registry.register(TestConstraint)

    def test_puzzle_and_imported_template_keep_typed_constraints_and_finish_proof(self) -> None:
        template, _ = import_file('Puzzles/NormalSudoku.suko', is_puzzle=False)
        puzzle, _ = import_file('Puzzles/Framework/9x9Easy.suko')

        self.assertEqual(
            template.finish_proof,
            'constructor; iterate 27 apply injOn_by_card; decide',
        )
        self.assertTrue(puzzle.constraints_by_kind['Given'])
        self.assertTrue(puzzle.constraints_by_kind['UniqueSet'])
        base = next(
            constraint
            for constraint in puzzle.top_level_constraint_instances()
            if constraint.name == 'base'
        )
        self.assertIsInstance(base, TemplateConstraint)
        self.assertEqual(base.kind, 'Template')
        self.assertEqual(base.finish_proof, template.finish_proof)

    def test_given_initialization_stages_grid_and_region_eliminations(self) -> None:
        region = constraint_registry.parse('row1', 'UniqueSet f {0, 1, 2}', 1)
        self.assertIsInstance(region, basic_tactics.UniqueSet)
        engine = SimpleNamespace(
            puzzle=SimpleNamespace(
                cell_count=3,
                symbols='Symbols4',
                symbols_python=[1, 2, 3, 4],
                constraints_by_kind={'UniqueSet': [region]},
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
        calls: list[str] = []
        given = constraint_registry.parse('given0', 'f 0 = 2', 0)

        constraint_registry.initialize(engine, given)

        self.assertEqual(engine.pending_step.grid_changes, {0: 2})
        self.assertEqual(
            engine.pending_step.elimination_changes,
            {
                1: {2: ('digit_in_region', (0, 'row1', 'c0'))},
                2: {2: ('digit_in_region', (0, 'row1', 'c0'))},
            },
        )
        self.assertIn(':= P.given0', calls[0])

    def test_finish_dispatch_uses_registered_handler_or_template_proof(self) -> None:
        calls: list[str] = []
        engine = SimpleNamespace(tactic=calls.append)
        unique_set = constraint_registry.parse('row', 'UniqueSet f {0, 1}', 0)
        template = TemplateConstraint.parse(
            'base',
            'NormalSudoku f',
            0,
            source_file='NormalSudoku.suko',
            finish_proof='template finish script',
        )

        constraint_registry.finish(engine, unique_set)
        constraint_registry.finish(engine, template)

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
        self.assertTrue(engine.current.hypotheses['UniqueSet'])
        self.assertTrue(engine.current.eliminations)
        self.assertEqual(engine.journal.protected_steps, 4)

    def test_setup_initializes_givens_before_unique_sets(self) -> None:
        puzzle, _ = import_file('Puzzles/Framework/9x9Easy.suko')
        fake_repl = FakeLeanRepl()
        with patch(
            'sudoku_prover_app.core.proof_engine.LeanLspRepl',
            return_value=fake_repl,
        ):
            engine = ProofEngine(puzzle)

        initialized_kinds: list[str] = []
        initialize = constraint_registry.initialize

        def record_initialization(engine: ProofEngine, constraint: Constraint) -> None:
            initialized_kinds.append(constraint.kind)
            initialize(engine, constraint)

        with patch.object(
            constraint_registry,
            'initialize',
            side_effect=record_initialization,
        ):
            engine.setup()

        given_indices = [
            index for index, kind in enumerate(initialized_kinds) if kind == 'Given'
        ]
        region_indices = [
            index for index, kind in enumerate(initialized_kinds) if kind == 'UniqueSet'
        ]
        self.assertTrue(given_indices)
        self.assertTrue(region_indices)
        self.assertLess(max(given_indices), min(region_indices))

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
            Delta(
                [],
                '',
                {cell: 1 for cell in range(puzzle.cell_count)},
                {},
                {},
            ),
            engine.current.proof_state,
        )
        engine.command('finish')

        self.assertIn(
            'constructor; iterate 27 apply injOn_by_card; decide',
            fake_repl.documents[-1],
        )


if __name__ == '__main__':
    unittest.main()
