from __future__ import annotations

from dataclasses import dataclass
from typing import TYPE_CHECKING, ClassVar, Dict, Type

if TYPE_CHECKING:
    from sudoku_prover_app.core.proof_engine import ProofEngine


@dataclass(frozen=True)
class Constraint:
    name: str
    kind: str
    lean_code: str
    data: object
    proof_reference: str
    order: int
    finish_proof: str | None = None
    opaque: bool = False
    in_hypotheses: bool = True

    constraint_kind: ClassVar[str] = 'Constraint'

    @classmethod
    def matches(cls, lean_code: str) -> bool:
        parts = lean_code.strip().split(maxsplit=1)
        return bool(parts) and parts[0] == cls.constraint_kind

    @classmethod
    def parse(
        cls,
        name: str,
        lean_code: str,
        order: int,
        proof_reference: str,
    ) -> Constraint:
        return cls(
            name,
            cls.constraint_kind,
            lean_code,
            lean_code,
            proof_reference,
            order,
        )

    def initialize(self, engine: ProofEngine) -> None:
        return

    def finish(self, engine: ProofEngine) -> None:
        if self.finish_proof is None:
            raise ValueError(
                f'No finish proof handler registered for constraint {self.kind} ({self.name})'
            )
        if not self.finish_proof.strip():
            raise ValueError(f'template finish proof for {self.name} is empty')
        engine.tactic(self.finish_proof)


@dataclass(frozen=True)
class OpaqueConstraint(Constraint):
    constraint_kind: ClassVar[str] = 'Opaque'

    @classmethod
    def parse(
        cls,
        name: str,
        lean_code: str,
        order: int,
        proof_reference: str,
    ) -> OpaqueConstraint:
        parts = lean_code.strip().split(maxsplit=1)
        kind = parts[0] if parts else 'Opaque'
        return cls(
            name,
            kind,
            lean_code,
            lean_code,
            proof_reference,
            order,
            opaque=True,
        )


@dataclass(frozen=True)
class TemplateConstraint(Constraint):
    constraint_kind: ClassVar[str] = 'Template'

    @classmethod
    def parse(
        cls,
        name: str,
        lean_code: str,
        order: int,
        proof_reference: str | None = None,
        *,
        source_file: str,
        finish_proof: str | None = None,
    ) -> TemplateConstraint:
        return cls(
            name,
            cls.constraint_kind,
            lean_code,
            source_file,
            proof_reference or f'H.{name}',
            order,
            finish_proof=finish_proof,
            in_hypotheses=False,
        )
ConstraintClass = Type[Constraint]


class ConstraintRegistry:
    def __init__(self) -> None:
        self._registrations: Dict[str, ConstraintClass] = {}

    def register(self, constraint_class: ConstraintClass) -> None:
        if not isinstance(constraint_class, type) or not issubclass(
            constraint_class, Constraint
        ):
            raise TypeError('constraint registration must be a Constraint subclass')
        kind = constraint_class.constraint_kind
        if kind in self._registrations:
            raise ValueError(f'constraint type {kind} is already registered')
        self._registrations[kind] = constraint_class

    def parse(
        self,
        name: str,
        lean_code: str,
        order: int,
        proof_reference: str | None = None,
    ) -> Constraint:
        reference = proof_reference or f'P.{name}'
        for constraint_class in self._registrations.values():
            if constraint_class.matches(lean_code):
                parts = lean_code.strip().split(maxsplit=1)
                if len(parts) == 1 and parts[0] == constraint_class.constraint_kind:
                    raise ValueError(
                        f'Constraint {name} of type {constraint_class.constraint_kind} has no data'
                    )
                return constraint_class.parse(name, lean_code, order, reference)
        return OpaqueConstraint.parse(name, lean_code, order, reference)

    def initialize(self, engine: ProofEngine, constraint: Constraint) -> None:
        constraint.initialize(engine)

    def finish(self, engine: ProofEngine, constraint: Constraint) -> None:
        constraint.finish(engine)


constraint_registry = ConstraintRegistry()
