

from __future__ import annotations

from collections import defaultdict
from copy import deepcopy
from dataclasses import dataclass, field
from types import MappingProxyType
from typing import Any, Callable, Dict, Generator, Iterable, List, Mapping, Tuple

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

@dataclass
class State:
    """Materialized state from the journal. Not for editing"""

    grid: List[int | str | None]
    commands_list: List[str] = field(default_factory=lambda: list())
    lean_file: str = ''
    eliminations: Dict[int,Dict[int | str,Tuple[str,Any] | None]] = field(default_factory=lambda: defaultdict(dict))
    hypotheses: Dict[str,Constraint] = field(default_factory=lambda: dict())

    def copy(self) -> "State":
        """Create a copy of this state"""
        return State(
            self.grid.copy(),
            self.commands_list.copy(),
            self.lean_file,
            deepcopy(self.eliminations),
            deepcopy(self.hypotheses),
        )
    
@dataclass
class Delta:
    """A committed command or collapsed subproof"""
    user_commands: List[str]
    lean_code: str
    grid_changes: Mapping[int,int | str | None]
    elimination_changes: Mapping[int,Mapping[int | str,Tuple[str,Any] | None]]
    hypotheses_changes: Mapping[str, Constraint | None]
    inverse_command_count: int
    inverse_lean_code_length: int
    inverse_grid_changes: Mapping[int, int | str | None]
    inverse_elimination_changes: Mapping[int, Mapping[int | str, Tuple[str, Any] | None]]
    inverse_hypotheses_changes: Mapping[str, Constraint | None]


class Journal:
    """keeps track of the command history, every delta is a command or collapsed subproof. Also keeps track of the most up to date state"""

    def __init__(
        self,
        state_factory: Callable[[], State] | None = None,
    ):
        self.protected_steps = 0
        # get state management setup
        self._state_factory = state_factory or (lambda: State([]))

        self._current_state = self._state_factory()
        self._history: List[Delta] = []

    def __iter__(self):
        return iter(self._history)
    
    def __len__(self):
        return len(self._history)

    def get_current_state(self) -> State:
        """Return the owned live State; callers should treat it as read-only."""
        return self._current_state

    def add(self, step: PendingStep) -> None:
        """Create, append, and apply a delta from a pending step."""
        assert isinstance(step, PendingStep)
        
        delta = self._create_delta(step, self._current_state)

        self._apply_delta(delta)
        self._history.append(delta)

    @staticmethod
    def _create_delta(step: PendingStep, state: State) -> Delta:
        return Delta(
            user_commands=list(step.user_commands),
            lean_code=step.lean_code,
            grid_changes=dict(step.grid_changes),
            elimination_changes={cell: dict(changes) for cell, changes in step.elimination_changes.items()},
            hypotheses_changes=dict(step.hypotheses_changes),
            # now the inverse stuff
            inverse_command_count=len(step.user_commands),
            inverse_lean_code_length=len(step.lean_code),
            inverse_grid_changes={
                cell: state.grid[cell]
                for cell in step.grid_changes
            },
            inverse_elimination_changes={
                cell: {
                    digit: state.eliminations[cell].get(digit)
                    for digit in changes
                }
                for cell, changes in step.elimination_changes.items()
            },
            inverse_hypotheses_changes={
                name: state.hypotheses.get(name)
                for name in step.hypotheses_changes
            },
        )

    def _apply_delta(
        self,
        delta: Delta,
    ) -> None:
        self._apply_delta_to(self._current_state, delta)

    @staticmethod
    def _apply_delta_to(
        state: State,
        delta: Delta,
    ) -> None:

        # add the new commands
        state.commands_list.extend(delta.user_commands)
        # add the new proof text
        state.lean_file += delta.lean_code
        Journal._apply_state_changes(
            state,
            delta.grid_changes,
            delta.elimination_changes,
            delta.hypotheses_changes,
        )

    @staticmethod
    def _apply_inverse_to(
        state: State,
        delta: Delta,
    ) -> None:
        if delta.inverse_command_count:
            del state.commands_list[-delta.inverse_command_count:]
        if delta.inverse_lean_code_length:
            state.lean_file = state.lean_file[:-delta.inverse_lean_code_length]
        Journal._apply_state_changes(
            state,
            delta.inverse_grid_changes,
            delta.inverse_elimination_changes,
            delta.inverse_hypotheses_changes,
        )

    @staticmethod
    def _apply_state_changes(
        state: State,
        grid_changes: Mapping[int, int | str | None],
        elimination_changes: Mapping[
            int, Mapping[int | str, Tuple[str, Any] | None]
        ],
        hypotheses_changes: Mapping[str, Constraint | None],
    ) -> None:
        for cell, digit in grid_changes.items():
            state.grid[cell] = digit
        for cell, changes in elimination_changes.items():
            for digit, reason in changes.items():
                if reason is None:
                    if cell in state.eliminations:
                        state.eliminations[cell].pop(digit, None)
                else:
                    state.eliminations[cell][digit] = reason
        # make changes to the hypotheses
        for name, constraint in hypotheses_changes.items():
            if constraint is None:
                state.hypotheses.pop(name, None)
            else:
                state.hypotheses[name] = constraint

    def commands(self) -> Generator[str, None, None]:
        """commands gives the full list of commands, including all setup stuff, use export_commands to not include setup"""
        for delta in self._history:
            yield from delta.user_commands
    
    def export_commands(self) -> Generator[str,None,None]:
        """export_commands gives the list of user commands, not the ones created by setup"""
        for delta in self._history[self.protected_steps:]:
            yield from delta.user_commands

    def lean_code_file(self) -> str:
        """returns the whole line code file"""
        # return self._current_state.lean_file
        return ''.join(delta.lean_code for delta in self._history)


    def commands_after(self, start: int) -> List[str]:
        """Get the commands from the start index to the end of the journal"""
        self._validate_active_range(start)
        return [
            command
            for delta in self._history[start:]
            for command in delta.user_commands
        ]

    def lean_code_after(self, start: int) -> str:
        """Get the lean code from the start index to the end of the journal"""
        self._validate_active_range(start)
        return ''.join(delta.lean_code for delta in self._history[start:])

    def _validate_active_range(self, start: int) -> None:
        if not self.protected_steps <= start <= len(self._history):
            raise ValueError('journal range is outside active, unprotected history')

    def pop(self) -> Delta:
        """Undo and remove the last delta from the journal. Use delta invers to recreate state"""
        if len(self._history) <= self.protected_steps:
            raise ValueError('Could not pop from journal, steps are protected or list is empty')
        delta = self._history.pop()
        self._apply_inverse_to(self._current_state, delta)
        
        return delta

    def copy(self) -> Journal:
        """make a copy of the journal, not used yet, but here if needed"""
        history, current_state = deepcopy((self._history, self._current_state))
        copied = Journal(lambda: current_state)
        copied._state_factory = self._state_factory
        copied.protected_steps = self.protected_steps
        copied._history = history
        return copied

    def truncate_with_state(self,index: int,state: State) -> None:
        """Truncate history at an index and use the known state at that boundary."""
        if not self.protected_steps <= index <= len(self._history):
            raise ValueError('journal truncation overlaps protected history or is out of range')
        del self._history[index:]
        self._current_state = state
