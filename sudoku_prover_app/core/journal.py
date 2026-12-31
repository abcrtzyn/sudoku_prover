

from __future__ import annotations

from collections import defaultdict
from copy import deepcopy
from dataclasses import dataclass, field
from types import MappingProxyType
from typing import Any, Dict, Generator, Iterable, List, Mapping, Tuple

from sudoku_prover_app.core.constraint_registry import Constraint


@dataclass(frozen=True)
class PendingStep:
    """Immutable snapshot of uncommitted proof output and staged state changes."""

    user_commands: Tuple[str, ...] = ()
    lean_code: str = ''
    grid_changes: Mapping[int, int | str | None] = field(default_factory=lambda: dict())
    elimination_changes: Mapping[
        int, Mapping[int | str, Tuple[str, Any] | None]
    ] = field(default_factory=lambda: dict())
    hypotheses_changes: Mapping[str, Constraint | None] = field(default_factory=lambda: dict())

    def copy(self) -> PendingStep:
        return self

    def __post_init__(self) -> None:
        object.__setattr__(self, 'user_commands', tuple(self.user_commands))
        object.__setattr__(
            self,
            'grid_changes',
            MappingProxyType(dict(self.grid_changes)),
        )
        object.__setattr__(
            self,
            'elimination_changes',
            MappingProxyType({
                cell: MappingProxyType(dict(changes))
                for cell, changes in self.elimination_changes.items()
            }),
        )
        object.__setattr__(
            self,
            'hypotheses_changes',
            MappingProxyType(dict(self.hypotheses_changes)),
        )

    def with_user_command(self, command: str) -> PendingStep:
        return PendingStep(
            self.user_commands + (command,),
            self.lean_code,
            self.grid_changes,
            self.elimination_changes,
            self.hypotheses_changes,
        )

    def with_lean_code(self, lean_code: str) -> PendingStep:
        return PendingStep(
            self.user_commands,
            self.lean_code + lean_code,
            self.grid_changes,
            self.elimination_changes,
            self.hypotheses_changes,
        )

    def with_grid_change(self, cell: int, value: int | str | None) -> PendingStep:
        changes = dict(self.grid_changes)
        changes[cell] = value
        return PendingStep(
            self.user_commands,
            self.lean_code,
            changes,
            self.elimination_changes,
            self.hypotheses_changes,
        )

    def with_elimination_change(
        self,
        cell: int,
        digit: int | str,
        reason: Tuple[str, Any] | None,
    ) -> PendingStep:
        changes = {
            existing_cell: dict(cell_changes)
            for existing_cell, cell_changes in self.elimination_changes.items()
        }
        changes.setdefault(cell, {})[digit] = reason
        return PendingStep(
            self.user_commands,
            self.lean_code,
            self.grid_changes,
            changes,
            self.hypotheses_changes,
        )

    def with_hypothesis_change(
        self,
        name: str,
        constraint: Constraint | None,
    ) -> PendingStep:
        changes = dict(self.hypotheses_changes)
        changes[name] = constraint
        return PendingStep(
            self.user_commands,
            self.lean_code,
            self.grid_changes,
            self.elimination_changes,
            changes,
        )

    def take_state_changes(self) -> Tuple[PendingStep, PendingStep]:
        """Return two pending steps
        - the first contains the commands and proof code
        - the second contains the changes in python data structures: grid, eliminations, and hypotheses"""
        
        pending_output = PendingStep(
            user_commands=self.user_commands,
            lean_code=self.lean_code,
        )
        state_changes = PendingStep(
            grid_changes=self.grid_changes,
            elimination_changes=self.elimination_changes,
            hypotheses_changes=self.hypotheses_changes,
        )
        return pending_output, state_changes

    def with_state_changes(self, changes: PendingStep) -> PendingStep:
        return PendingStep(
            self.user_commands,
            self.lean_code,
            changes.grid_changes,
            changes.elimination_changes,
            changes.hypotheses_changes,
        )

    def with_proof_history(
        self,
        user_commands: Iterable[str],
        lean_code: str,
    ) -> PendingStep:
        return PendingStep(
            tuple(user_commands),
            lean_code,
            self.grid_changes,
            self.elimination_changes,
            self.hypotheses_changes,
        )

    def __deepcopy__(self, memo: Dict[int, Any]) -> PendingStep:
        memo[id(self)] = self
        return self

    def to_delta(self, before_state: State) -> Delta:
        return Delta(
            list(self.user_commands),
            self.lean_code,
            dict(self.grid_changes),
            {
                cell: dict(changes)
                for cell, changes in self.elimination_changes.items()
            },
            dict(self.hypotheses_changes),
            before_state.copy(),
        )


@dataclass
class State:
    grid: List[int | str | None]
    commands_list: List[str] = field(default_factory=lambda: list())
    lean_file: str = ''
    eliminations: Dict[int,Dict[int | str,Tuple[str,Any] | None]] = field(default_factory=lambda: defaultdict(dict))
    hypotheses: Dict[str,Constraint] = field(default_factory=lambda: dict())
    # proof_state is the lean context. proof_state is None if unknown, [] if no goals, has items when there are goals
    proof_state: List[str] | None = field(default=None)

    def copy(self) -> "State":
        """Create a copy of this state"""
        return State(
            self.grid.copy(),
            self.commands_list.copy(),
            self.lean_file,
            deepcopy(self.eliminations),
            deepcopy(self.hypotheses),
            self.proof_state.copy() if self.proof_state is not None else None,
        )

    def add_journal(self, jrnl: Journal):
        for delta in jrnl:
            self.add_delta(delta)
        self.proof_state = None
    

    def add_delta(self, delta: Delta, proof_state: List[str] | None = None):
        self.commands_list += delta.user_commands
        self.lean_file += delta.lean_code
        for cell, digit in delta.grid_changes.items():
            self.grid[cell] = digit
        for cell, d in delta.elimination_changes.items():
            for digit, info in d.items():
                if info is None:
                    if cell in self.eliminations:
                        self.eliminations[cell].pop(digit, None)
                        if not self.eliminations[cell]:
                            del self.eliminations[cell]
                else:
                    self.eliminations[cell][digit] = info
        for name, constraint in delta.hypotheses_changes.items():
            if constraint is None:
                del self.hypotheses[name]
            else:
                self.hypotheses[name] = constraint

        self.proof_state = proof_state

    def count_goals(self):
        if self.proof_state is None:
            raise Exception('proof state is unknown at count_goals')
        return len(self.proof_state)

@dataclass
class Delta:
    """A committed command or collapsed subproof with reversible state metadata."""
    user_commands: List[str]
    lean_code: str
    grid_changes: Mapping[int,int | str | None]
    elimination_changes: Mapping[int,Mapping[int | str,Tuple[str,Any] | None]]
    hypotheses_changes: Mapping[str, Constraint | None]
    before_state: State | None = None

    def inverse(self) -> "Delta":
        """Return the state-only inverse; proof text and command history are not reversed."""
        if self.before_state is None:
            raise ValueError('delta does not contain a state snapshot')
        return Delta(
            [],
            '',
            {cell: self.before_state.grid[cell] for cell in self.grid_changes},
            {
                cell: {
                    digit: self.before_state.eliminations.get(cell, {}).get(digit)
                    for digit in changes
                }
                for cell, changes in self.elimination_changes.items()
            },
            {
                name: self.before_state.hypotheses.get(name)
                for name in self.hypotheses_changes
            },
            self.before_state.copy(),
        )


class Journal:
    """Journal keeps track of the command history, every commit and the changes made are stored here"""

    def __init__(self, history: Iterable[Delta] | None = None, protected_steps: int = 0):
        self._history = list(history) if history is not None else []
        if not 0 <= protected_steps <= len(self._history):
            raise ValueError('protected step count must be within journal history')
        self.protected_steps = protected_steps

    def __iter__(self):
        return iter(self._history)
    
    def __len__(self):
        return len(self._history)

    def add(self,delta: Delta):
        self._history.append(delta)
    
    def pop(self) -> Delta:
        if len(self._history) <= self.protected_steps:
            raise ValueError('Could not pop from journal, steps are protected or list is empty')
        return self._history.pop()

    def pop_subproof(self, index: int):
        if not self.protected_steps <= index <= len(self._history):
            raise ValueError('subproof boundary overlaps protected history or is out of range')
        steps = self._history[index:]
        self._history = self._history[:index]
        return Journal(steps)

    def copy(self) -> Journal:
        return Journal(deepcopy(self._history), self.protected_steps)

    def truncate(self, index: int) -> None:
        """Go back to journal entry index, delete all future entries, can not go past protected steps"""

        if not self.protected_steps <= index <= len(self._history):
            raise ValueError('journal truncation overlaps protected history or is out of range')
        del self._history[index:]


    def commands(self) -> Generator[str, None, None]:
        """commands gives the full list of commands, including all setup stuff, use export_commands to not include setup"""
        for delta in self._history:
            yield from delta.user_commands
    
    def export_commands(self) -> Generator[str,None,None]:
        """export_commands gives the list of user commands, not the ones created by setup"""
        for delta in self._history[self.protected_steps:]:
            yield from delta.user_commands

    def lean_code_file(self) -> str:
        code_str = ''
        for delta in self._history:
            code_str += delta.lean_code
            
        return code_str
