

from dataclasses import dataclass, field, replace
from typing import Any, Dict, Generator, List, Tuple

from sudoku_prover_app.core.constraint_registry import (
    Constraint,
    TemplateConstraint,
    constraint_registry,
)

# these tell python exactly what and in what order the symbols are
# very important
SYMBOLS_DICT: Dict[str,List[Any]] = {
    'Symbols4': [1,2,3,4],
    'SymbolsABCD': ['A','B','C','D'],
    'Symbols9': [1,2,3,4,5,6,7,8,9]
}


@dataclass
class Puzzle:
    metadata: Dict[str,str]
    cell_count: int
    cell_layout: List[Tuple[int,int]]
    symbols: str
    symbols_python: List[Any] = field(init=False)

    # Constraints declared directly in the file in the constraints section
    # name is paired with the value of some actual lean code
    puzzle_level_constraints: Dict[str,str]
    
    # these are actually the constraint name keying the (file name, lean code)
    import_constraints: Dict[str,Tuple[str,str]]

    # The flattened constraints obtained from the import templates qualified. A constraint from base looks like base.row1
    # does not contain any top level constraints
    imported_constraints: Dict[str,str]

    lean_imports: List[str]
    cell_count_defined_in_file: bool
    cell_layout_defined_in_file: bool
    symbols_defined_in_file: bool
    import_finish_proofs: Dict[str, str] = field(default_factory=dict)
    constraints_by_kind: Dict[str, List[Constraint]] = field(init=False, default_factory=dict)
    constraints_by_name: Dict[str, Constraint] = field(init=False, default_factory=dict)

    def __post_init__(self):
        # This runs immediately after __init__

        # go find the symbols definition
        if self.symbols not in SYMBOLS_DICT:
            raise ValueError(f'No python implementation of {self.symbols}')
        self.symbols_python = SYMBOLS_DICT[self.symbols]

        self.constraints_by_kind = {}
        self.constraints_by_name = {}
        for order, (name, lean_code) in enumerate(self.qualified_constraints()):
            constraint = constraint_registry.parse(name, lean_code, order)
            self.constraints_by_kind.setdefault(constraint.kind, []).append(constraint)
            self.constraints_by_name[name] = constraint


    def generate_lean_structure(self) -> str:
        definition = f"structure Puzzle (f: Nat -> {self.symbols}) where\n"
        definition += f"  outside_grid: ∀ x, x ≥ {self.cell_count} -> f x = {self.symbols_python[0]}\n"
        
        for constraint in self.top_level_constraint_instances():
            definition += f"  {constraint.name}: {constraint.lean_code}\n"
            

        return definition
    
    def top_level_constraints(self) -> Generator[Tuple[str,str],None,None]:
        """Yield Lean structure fields declared directly by this puzzle.

        This includes imported template fields such as
        `base: NormalSudoku f` and local constraints such as `given0: f 0 = 3`.
        """
        for constraint in self.top_level_constraint_instances():
            yield constraint.name, constraint.lean_code

    def constraints_in_order(self) -> List[Constraint]:
        return sorted(
            (constraint for group in self.constraints_by_kind.values() for constraint in group),
            key=lambda constraint: constraint.order,
        )

    def top_level_constraint_instances(self) -> Generator[Constraint, None, None]:
        order = 0
        for name, (source_file, lean_code) in self.import_constraints.items():
            yield TemplateConstraint.parse(
                name,
                lean_code,
                order,
                source_file=source_file,
                finish_proof=self.import_finish_proofs.get(name),
            )
            order += 1

        for name, lean_code in self.puzzle_level_constraints.items():
            constraint = self.constraints_by_name.get(name)
            if constraint is None:
                constraint = constraint_registry.parse(name, lean_code, order)
            yield replace(constraint, order=order)
            order += 1
    
    def qualified_constraints(self) -> Generator[Tuple[str,str],None,None]:
        """Yield individual constraint names and Lean expressions.

        Imported constraints are qualified with their alias, as in
        `base.row1: UniqueSet f {...}`. Local constraints are returned directly,
        as in `given0: f 0 = 3`. Aggregate import fields such as `base` are excluded.
        """
        for constraint_dict in [self.imported_constraints, self.puzzle_level_constraints]:
            yield from constraint_dict.items()


@dataclass
class Template:
    # lean source file will be added to imports
    metadata: Dict[str,str] = field(init=False)
    lean_source: str
    lean_code: str
    finish_proof: str
    cell_count: int | None
    cell_layout: List[Tuple[int,int]] | None
    symbols: str | None
    puzzle_level_constraints: Dict[str,str]
    import_constraints: Dict[str,Tuple[str,str]]
    imported_constraints: Dict[str,str]
    lean_imports: List[str]
    cell_count_defined_in_file: bool
    cell_layout_defined_in_file: bool
    symbols_defined_in_file: bool
    import_finish_proofs: Dict[str, str] = field(default_factory=dict)

    def top_level_constraints(self) -> Generator[Tuple[str,str],None,None]:
        yield from ((name, lean_code) for name, (_, lean_code) in self.import_constraints.items())
        yield from self.puzzle_level_constraints.items()
    
    def qualified_constraints(self) -> Generator[Tuple[str,str],None,None]:
        for constraint_dict in [self.imported_constraints, self.puzzle_level_constraints]:
            yield from constraint_dict.items()
