from __future__ import annotations

from dataclasses import dataclass
from inspect import Parameter, signature
from typing import Callable, Concatenate, Dict, Iterable, List, TYPE_CHECKING

from sudoku_prover_app.core.argument_parser import ArgumentSpec, IMPLEMENTED_TYPES
from sudoku_prover_app.core.core_types import ProofGenerator

if TYPE_CHECKING:
    from sudoku_prover_app.core.proof_engine import ProofEngine



@dataclass
class CommandEntry:
    func: Callable[Concatenate[ProofEngine,...],ProofGenerator]
    arguments: List[ArgumentSpec]
    help: str

    @property
    def arg_type(self) -> List[str]:
        """Legacy type-only view of the command argument schema."""
        return [argument.type for argument in self.arguments]

class CommandRegistry:
    def __init__(self):
        self.commands: Dict[str, CommandEntry] = {}
        
    def register(self, name: str, arg_types: Iterable[str | ArgumentSpec]):
        """Decorator to register a tactic with expected arguments"""
        arguments = [
            argument if isinstance(argument, ArgumentSpec)
            else ArgumentSpec(argument, remainder=argument == 'line')
            for argument in arg_types
        ]
        for index, argument in enumerate(arguments):
            if argument.type not in IMPLEMENTED_TYPES:
                raise NotImplementedError(f'argument parser says argument of type {argument.type} is not implemented')
            if argument.variadic and index != len(arguments) - 1:
                raise ValueError('variadic command arguments must be last')
            if argument.remainder and index != len(arguments) - 1:
                raise ValueError('remainder-of-line command arguments must be last')
            if argument.optional and any(not later.optional for later in arguments[index + 1:]):
                raise ValueError('required command arguments cannot follow optional arguments')

        def decorator(func: Callable[Concatenate['ProofEngine',...],ProofGenerator]):
            if not getattr(func, '_is_command_flow', False):
                raise TypeError('Tactic must have decoration @command_flow before being registered (means put @command_registry.register(), then @command_flow, then def func)')

            if name in self.commands:
                raise ValueError(f'command {name} is already registered')

            parameters = list(signature(func).parameters.values())[1:]
            if len(parameters) != len(arguments):
                raise TypeError(
                    f'command {name} has {len(parameters)} parameters but {len(arguments)} argument specifications'
                )
            for parameter, argument in zip(parameters, arguments):
                if argument.optional and parameter.default is Parameter.empty:
                    raise TypeError(f'optional argument {parameter.name} must have a default')

            self.commands[name] = CommandEntry(func, arguments, func.__doc__ or '')
            return func
        
        return decorator


command_registry = CommandRegistry()


