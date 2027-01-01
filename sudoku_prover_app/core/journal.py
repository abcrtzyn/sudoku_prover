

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

    def to_delta(self) -> Delta:
        return Delta(
            list(self.user_commands),
            self.lean_code,
            dict(self.grid_changes),
            {
                cell: dict(changes)
                for cell, changes in self.elimination_changes.items()
            },
            dict(self.hypotheses_changes),
        )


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

    # def restore(self, snapshot: State) -> None:
    #     """Restore this live state from a snapshot without replacing the object."""
    #     self.grid = snapshot.grid.copy()
    #     self.commands_list = snapshot.commands_list.copy()
    #     self.lean_file = snapshot.lean_file
    #     self.eliminations = deepcopy(snapshot.eliminations)
    #     self.hypotheses = deepcopy(snapshot.hypotheses)
    
@dataclass
class Delta:
    """A committed command or collapsed subproof"""
    user_commands: List[str]
    lean_code: str
    grid_changes: Mapping[int,int | str | None]
    elimination_changes: Mapping[int,Mapping[int | str,Tuple[str,Any] | None]]
    hypotheses_changes: Mapping[str, Constraint | None]


class Journal:
    """keeps track of the command history, every delta is a command or collapsed subproof. Also keeps track of the most up to date state"""

    def __init__(
        self,
        history: Iterable[Delta] | None = None,
        protected_steps: int = 0,
        state_factory: Callable[[], State] | None = None,
    ):
        # just picking up the history
        self._history = list(history) if history is not None else []

        if not 0 <= protected_steps <= len(self._history):
            raise ValueError('protected step count must be within journal history')
        self.protected_steps = protected_steps
        # get state management setup
        self._state_factory = state_factory or (lambda: State([]))

        self._current_state = self._state_factory()

        # and create the current state
        for delta in self._history:
            self._apply_delta(delta)

    def __iter__(self):
        return iter(self._history)
    
    def __len__(self):
        return len(self._history)

    def get_current_state(self) -> State:
        """Return the owned live State; callers should treat it as read-only."""
        return self._current_state

    def add(self, delta: Delta) -> None:
        """Append a delta and apply it to the current state"""
        # add the delta to the state
        self._apply_delta(delta)
        # add the delta to the end of the journal
        self._history.append(delta)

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
        # make the changes to the grid
        for cell, digit in delta.grid_changes.items():
            state.grid[cell] = digit
        # make changes to the eliminations
        for cell, changes in delta.elimination_changes.items():
            for digit, reason in changes.items():
                if reason is None:
                    if cell in state.eliminations:
                        state.eliminations[cell].pop(digit, None)
                        if not state.eliminations[cell]:
                            del state.eliminations[cell]
                else:
                    state.eliminations[cell][digit] = reason
        # make changes to the hypotheses
        for name, constraint in delta.hypotheses_changes.items():
            if constraint is None:
                state.hypotheses.pop(name, None)
            else:
                state.hypotheses[name] = constraint
        
    def restore_position(self, position: int) -> State:
        """Rebuild current State through the requested active history position."""
        if not self.protected_steps <= position <= len(self._history):
            raise ValueError('journal position overlaps protected history or is out of range')
        if position == self._position:
            return self._current_state

        rebuilt = self._state_factory()
        for delta in self._history[:position]:
            self._apply_delta_to(rebuilt, delta)
        
        self._current_state.restore(rebuilt)
        self._position = position
        return self._current_state

    def commands_between(self, start: int, end: int | None = None) -> List[str]:
        end = self._position if end is None else end
        self._validate_active_range(start, end)
        return [
            command
            for delta in self._history[start:end]
            for command in delta.user_commands
        ]

    def lean_code_after(self, start: int) -> str:
        self._validate_active_range(start)
        return ''.join(delta.lean_code for delta in self._history[start:])

    def _validate_active_range(self, start: int) -> None:
        if not self.protected_steps <= start <= len(self._history):
            raise ValueError('journal range is outside active, unprotected history')

    def replace_range(
        self,
        start: int,
        delta: Delta,
        state_before: State,
    ) -> None:
        """Replace an active history range with one collapsed delta."""
        self._validate_active_range(start, self._position)
        self._validate_delta_for_state(state_before, delta)
        self._current_state = state_before
        del self._history[start:self._position]
        self._position = start
        self.add(delta)
    
    def pop(self) -> Delta:
        """Pop the last delta off the journal"""
        if len(self._history) <= self.protected_steps:
            raise ValueError('Could not pop from journal, steps are protected or list is empty')
        delta = self._history.pop()
        # recreate the current state
        self.restore_position(len(self._history))
        return delta

    def copy(self) -> Journal:
        copied = Journal(
            deepcopy(self._history),
            self.protected_steps,
            self._state_factory,
        )
        copied.restore_position(self._position)
        return copied

    def truncate(self, index: int) -> None:
        """Go back to journal entry index, can not go past protected steps"""

        if not self.protected_steps <= index <= len(self._history):
            raise ValueError('journal truncation overlaps protected history or is out of range')
        self.restore_position(index)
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
        return ''.join(delta.lean_code for delta in self._history)
