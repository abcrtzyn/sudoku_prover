

from dataclasses import dataclass, field
from typing import Dict, Generator, List, Tuple

from sudoku_prover_app.core.constraint_registry import Constraint,TemplateConstraint

# these tell python exactly what and in what order the symbols are
# very important
SYMBOLS_DICT: Dict[str,List[int|str]] = {
    'Symbols4': [1,2,3,4],
    'SymbolsABCD': ['A','B','C','D'],
    'Symbols9': [1,2,3,4,5,6,7,8,9]
}


@dataclass
class Puzzle:
    metadata: Dict[str,str]
    cell_count: int
    cell_layout: List[Tuple[int,int]]
    symbols_str: str
    symbols: List[int|str] = field(init=False)

    # Constraints declared directly in the file in the constraints section
    # name is paired with the value of some actual lean code
    puzzle_level_constraints: Dict[str,Constraint]
    
    # these are actually the constraint name keying the (file name, lean code)
    import_constraints: Dict[str,TemplateConstraint]

    # The flattened constraints obtained from the import templates qualified. A constraint from base looks like base.row1
    # does not contain any top level constraints
    imported_constraints: Dict[str,Constraint]

    lean_imports: List[str]
    cell_count_defined_in_file: bool
    cell_layout_defined_in_file: bool
    symbols_defined_in_file: bool

    def __post_init__(self):
        # This runs immediately after __init__

        # go find the symbols definition
        if self.symbols_str not in SYMBOLS_DICT:
            raise ValueError(f'No python implementation of {self.symbols_str}')
        self.symbols = SYMBOLS_DICT[self.symbols_str]

    def generate_lean_structure(self) -> str:
        definition = f"structure Puzzle (f: Nat -> {self.symbols_str}) where\n"
        definition += f"  outside_grid: ∀ x, x ≥ {self.cell_count} -> f x = {self.symbols[0]}\n"
        
        for hypothesis, constraint in self.top_level_constraints():
            definition += f"  {hypothesis}: {constraint.lean_code}\n"
            
        return definition
    
    def top_level_constraints(self) -> Generator[Tuple[str,Constraint],None,None]:
        """Yield Lean structure fields declared directly by this puzzle.

        This includes imported template fields such as
        `base: NormalSudoku f` and local constraints such as `given0: f 0 = 3`.
        """
        yield from self.import_constraints.items()
        yield from self.puzzle_level_constraints.items()
    
    def qualified_constraints(self) -> Generator[Tuple[str,Constraint],None,None]:
        """Yield individual constraint names and Lean expressions.

        Imported constraints are qualified with their alias, as in
        `base.row1: UniqueSet f {...}`. Local constraints are returned directly,
        as in `given0: f 0 = 3`. Aggregate import fields such as `base` are excluded.
        """
        yield from self.imported_constraints.items()
        yield from self.puzzle_level_constraints.items()


@dataclass
class Template:
    # lean source file will be added to imports
    metadata: Dict[str,str] = field(init=False)
    lean_source: str
    lean_code: str
    finish_proof: str
    cell_count: int | None
    cell_layout: List[Tuple[int,int]] | None
    symbols_str: str | None
    puzzle_level_constraints: Dict[str,Constraint]
    import_constraints: Dict[str,TemplateConstraint]
    imported_constraints: Dict[str,Constraint]
    lean_imports: List[str]
    cell_count_defined_in_file: bool
    cell_layout_defined_in_file: bool
    symbols_defined_in_file: bool

    def top_level_constraints(self) -> Generator[Tuple[str,Constraint],None,None]:
        """Yield Lean structure fields declared directly by this puzzle.

        This includes imported template fields such as
        `base: NormalSudoku f` and local constraints such as `given0: f 0 = 3`.
        """
        yield from self.import_constraints.items()
        yield from self.puzzle_level_constraints.items()
    
    def qualified_constraints(self) -> Generator[Tuple[str,Constraint],None,None]:
        """Yield individual constraint names and Lean expressions.

        Imported constraints are qualified with their alias, as in
        `base.row1: UniqueSet f {...}`. Local constraints are returned directly,
        as in `given0: f 0 = 3`. Aggregate import fields such as `base` are excluded.
        """
        yield from self.imported_constraints.items()
        yield from self.puzzle_level_constraints.items()
