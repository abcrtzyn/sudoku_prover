

from dataclasses import dataclass
from enum import Enum, auto
from typing import Any, Callable, Generator


@dataclass(frozen=True)
class LeanDiagnostic:
    message: str
    severity: int
    start_line: int | None = None
    start_character: int | None = None

    @classmethod
    def from_payload(cls, payload: dict[str, Any]) -> "LeanDiagnostic":
        location = payload.get('range', {}).get('start', {})
        return cls(
            message=str(payload.get('message', 'Lean diagnostic')),
            severity=int(payload.get('severity', 1)),
            start_line=location.get('line'),
            start_character=location.get('character'),
        )


@dataclass(frozen=True)
class LeanCheckResult:
    goals: list[str]
    diagnostics: list[LeanDiagnostic]


class LeanCheckError(RuntimeError):
    def __init__(self, diagnostics: list[LeanDiagnostic]):
        self.diagnostics = diagnostics
        message = '\n'.join(diagnostic.message for diagnostic in diagnostics)
        super().__init__(message or 'Lean rejected the document')


class CommandError(Exception):
    pass


class CommandStatus(Enum):
    COMMITTED = auto()
    CONTROL = auto()
    REJECTED = auto()


@dataclass(frozen=True)
class CommandOutcome:
    status: CommandStatus
    prompt: str | None


ProofGenerator = Generator[str | CommandError,'ProofGenerator',None]
ValidateFunc = Callable[[],None]
RunFunc = Callable[[],ProofGenerator|None]
CommandTemplate = Generator[ValidateFunc,None,RunFunc]
