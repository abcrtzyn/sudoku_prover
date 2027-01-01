

        


from sudoku_prover_app.core.proof_engine import ProofEngine
from sudoku_prover_app.core.puzzle import Puzzle


def main(puzzle: Puzzle,engine: ProofEngine):
    while True:
        if len(engine.current_proof_state) > 0:
            print(engine.current_proof_state[0])
        cmd = input(f'{engine.terminal_prompt}{' ' if engine.terminal_prompt else ''}> ').strip()
        engine.command(cmd)
