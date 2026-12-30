from __future__ import annotations

from abc import ABC, abstractmethod
from dataclasses import dataclass
import re
from typing import TYPE_CHECKING, ClassVar, Dict, Protocol, Type, TypeVar

if TYPE_CHECKING:
    from sudoku_prover_app.core.proof_engine import ProofEngine



class ConstraintProtocol(Protocol):
    @classmethod
    def parse(cls: type[C], lean_code: str) -> C: ...
    def initialize(self, engine: ProofEngine, hyp_name: str) -> None: ...
    def finish(self, engine: ProofEngine) -> None: ...


@dataclass(frozen=True)
class Constraint(ConstraintProtocol,ABC):
    kind: ClassVar[str]
    # hypothesis: str
    lean_code: str

    @classmethod
    @abstractmethod
    def parse(cls, lean_code: str) -> Constraint: ...

    @abstractmethod
    def initialize(self, engine: ProofEngine, hyp_name: str) -> None: ...

    @abstractmethod
    def finish(self, engine: ProofEngine) -> None: ...

C = TypeVar('C',bound=ConstraintProtocol)


class ConstraintRegistry:

    def __init__(self) -> None:
        self.constraint_types: Dict[str, Type[Constraint]] = {}

    def register(self, kind: str):
        """Decorator to register a constraint class"""

        def decorator(constraint_class: Type[C]) -> Type[C]:
            assert issubclass(constraint_class, Constraint)

            # check that the abstract methods are implemented
            if constraint_class.__abstractmethods__:
                missing = ', '.join(sorted(constraint_class.__abstractmethods__))
                raise TypeError(f"Cannot register {constraint_class.__name__}; missing abstract methods: {missing}")

            # make sure the parse method is a class method
            if not isinstance(constraint_class.__dict__.get("parse"), classmethod):
                raise TypeError(f'{constraint_class.__name__}.parse must be a @classmethod')

            if kind in self.constraint_types:
                raise ValueError(f'constraint type {kind} is already registered')
            self.constraint_types[kind] = constraint_class

            constraint_class.kind = kind

            return constraint_class

        return decorator

    def parse_constraint(self, hyp_name: str, lean_code: str):
        word = lean_code.split(' ',1)[0]
        cls = self.constraint_types.get(word)
        if cls is None:
            if re.fullmatch(r'\s*f\s+(\d+)\s*=\s*([^\s]+)\s*', lean_code):
                cls = self.constraint_types['Given']
            else:
                cls = self.constraint_types['Opaque']
            
        return cls.parse(lean_code)
            
    # def parse(
    #     self,
    #     name: str,
    #     lean_code: str,
    #     order: int,
    #     proof_reference: str | None = None,
    # ) -> Constraint:
    #     reference = proof_reference or f'P.{name}'
    #     for constraint_class in self._registrations.values():
    #         if constraint_class.matches(lean_code):
    #             parts = lean_code.strip().split(maxsplit=1)
    #             if len(parts) == 1 and parts[0] == constraint_class.constraint_kind:
    #                 raise ValueError(
    #                     f'Constraint {name} of type {constraint_class.constraint_kind} has no data'
    #                 )
    #             return constraint_class.parse(name, lean_code, order, reference)
    #     return OpaqueConstraint.parse(name, lean_code, order, reference)

    # def initialize(self, engine: ProofEngine, constraint: Constraint) -> None:
    #     constraint.initialize(engine)

    # def finish(self, engine: ProofEngine, constraint: Constraint) -> None:
    #     constraint.finish(engine)


constraint_registry = ConstraintRegistry()


@dataclass(frozen=True)
class OpaqueConstraint(Constraint):
    constraint_kind: ClassVar[str] = 'Opaque'

    # @classmethod
    # def parse(
    #     cls,
    #     name: str,
    #     lean_code: str,
    #     order: int,
    #     proof_reference: str,
    # ) -> OpaqueConstraint:
    #     parts = lean_code.strip().split(maxsplit=1)
    #     kind = parts[0] if parts else 'Opaque'
    #     return cls(
    #         name,
    #         kind,
    #         lean_code,
    #         lean_code,
    #         proof_reference,
    #         order,
    #         opaque=True,
    #     )


@constraint_registry.register("Template")
@dataclass(frozen=True)
class TemplateConstraint(Constraint):
    import_file: str
    finish_proof_text: str

    @classmethod
    def parse(cls, lean_code: str):
        raise RuntimeError('parse is not the intended way to make a Template Constraint, please instantate normally')
        
    def initialize(self, engine: ProofEngine, hyp_name: str) -> None:
        return

    def finish(self,engine: ProofEngine) -> None:
        if self.finish_proof_text == '':
            raise ValueError(f'no finish proof text was provided for a template hypothesis')
        engine.tactic(self.finish_proof_text)
