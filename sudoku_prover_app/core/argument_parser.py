


import re
from dataclasses import dataclass
from typing import TYPE_CHECKING, Any, Iterable, List

if TYPE_CHECKING:
    from sudoku_prover_app.core.proof_engine import ProofEngine

IMPLEMENTED_TYPES = {'cell','symbol','term','line'}


@dataclass(frozen=True)
class ArgumentSpec:
    type: str
    optional: bool = False
    variadic: bool = False
    remainder: bool = False

    def __post_init__(self):
        if self.type not in IMPLEMENTED_TYPES:
            raise ValueError(f'argument type {self.type} is not implemented')
        if self.variadic and self.remainder:
            raise ValueError('an argument cannot be both variadic and remainder-of-line')


def _as_specs(arg_types: Iterable[str | ArgumentSpec]) -> List[ArgumentSpec]:
    return [
        arg_type if isinstance(arg_type, ArgumentSpec)
        else ArgumentSpec(arg_type, remainder=arg_type == 'line')
        for arg_type in arg_types
    ]


def _parse_value(engine: 'ProofEngine', value: str, arg_type: str) -> Any:
    match arg_type:
        case 'cell':
            try:
                cell = int(value)
            except ValueError as error:
                raise ValueError(f'cell must be an integer, got "{value}"') from error
            if not (0 <= cell < engine.puzzle.cell_count):
                raise ValueError(f'cell {cell} out of range')
            return cell
        case 'symbol':
            if value in engine.puzzle.symbols_python:
                return value
            try:
                numeric_value = int(value)
            except ValueError:
                numeric_value = None
            if numeric_value in engine.puzzle.symbols_python:
                return numeric_value
            raise ValueError(f'symbol {value} not in symbols')
        case 'term' | 'line':
            return value
        case _:
            raise ValueError(f'unknown argument type {arg_type}')



def parse_args(engine: 'ProofEngine', params_string: str, arg_types: Iterable[str | ArgumentSpec]):
    specs = _as_specs(arg_types)
    tokens = list(re.finditer(r'\S+', params_string))
    token_index = 0
    parsed_args: List[Any] = []

    for spec in specs:
        if spec.remainder:
            if token_index == len(tokens):
                if spec.optional:
                    continue
                raise ValueError(f'missing argument of type {spec.type}')
            raw_value = params_string[tokens[token_index].start():].strip()
            parsed_args.append(_parse_value(engine, raw_value, spec.type))
            token_index = len(tokens)
            continue

        if spec.variadic:
            remaining = [token.group() for token in tokens[token_index:]]
            if not remaining and not spec.optional:
                raise ValueError(f'missing argument of type {spec.type}')
            parsed_args.append([_parse_value(engine, value, spec.type) for value in remaining])
            token_index = len(tokens)
            continue

        if token_index == len(tokens):
            if spec.optional:
                continue
            raise ValueError(f'missing argument of type {spec.type}')
        parsed_args.append(_parse_value(engine, tokens[token_index].group(), spec.type))
        token_index += 1

    if token_index < len(tokens):
        extras = [token.group() for token in tokens[token_index:]]
        raise ValueError(f'too many arguments given: "{' '.join(extras)}"')

    return parsed_args
