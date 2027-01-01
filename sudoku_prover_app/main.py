# this is the main file that the cli interacts with
# should have options for solve, edit, verify, edit from template, anything really

import argparse

from sudoku_prover_app.core.proof_engine import ProofEngine
from sudoku_prover_app.io.file_parser import import_file

import sudoku_prover_app.tactics # pyright: ignore[reportUnusedImport]


def solve(file_name: str, cont: bool, headless: bool):
    """Begin solving the puzzle in the file given by file_name using the UI. 
    If cont, continue from where the proof left off, otherwise, start with no proof steps"""
    
    puzzle, proof_text = import_file(file_name)

    print('starting up Lean Server',end=' ',flush=True)
    with ProofEngine(puzzle) as engine:
        print('done')

        if cont:
            engine.execute_batch(proof_text, file_name)
        if headless:
            from sudoku_prover_app.ui import terminal_ui
            terminal_ui.main(puzzle, engine)
        else:
            print('starting up the UI')
            from sudoku_prover_app.ui import solver_ui # This keeps arcade from trying to run for other commands like verify
            solver_ui.main(puzzle, engine)


def verify(file_name: str):
    """Verify the proof steps of the puzzle given by file_name"""
    puzzle, proof_text = import_file(file_name)

    print('starting up Lean Server',end=' ',flush=True)
    with ProofEngine(puzzle) as engine:
        print('done')

        print('running through the proof')
        engine.execute_batch(proof_text, file_name)

        if engine.is_finished():
            print('the proof is correct')
        else:
            print("the proof looks incomplete")
            print("ended with the following proof state")
            print(engine.current.grid)
            print(engine.current.hypotheses)
            print(engine.current_proof_state)
            exit(2)


def edit(file_name: str, start_blank: bool, template: bool):
    """Edit a puzzle file
    NOT IMPLEMENTED
    give a file name to edit
    start blank to start with nothing
    start from a template"""
    if start_blank:
        # edit from blank
        pass
    elif file_name:
        # edit from file
        pass
    else:
        print('No file given to edit or blank option not set')
        exit(1)
    raise NotImplementedError('edit mode not implemented yet')


def main():
    opt_file_parser = argparse.ArgumentParser(add_help=False)
    opt_file_parser.add_argument("file",nargs="?",help="The target file")

    req_file_parser = argparse.ArgumentParser(add_help=False)
    req_file_parser.add_argument("file",help="The target file")

    parser = argparse.ArgumentParser(description="Solve sudokus")
    subparsers = parser.add_subparsers(dest="command", help="Available commands",required=True)
    # solve
    solve_parser = subparsers.add_parser("solve", parents=[req_file_parser],help="Open the UI and solve")
    group = solve_parser.add_mutually_exclusive_group()
    group.add_argument("-c","--continue",action="store_true",dest="cont",default=True,help="Continue from end of the proof text (Default)")
    group.add_argument("-f","--fresh",action="store_false",dest="cont",help="Start the proof from the beginning")
    solve_parser.add_argument('--headless',action="store_true",help="Start solve with no ui, for testing one command at a time or the ProofEngine Controls like undo")
    # verify
    verify_parser = subparsers.add_parser("verify",parents=[req_file_parser],help="Check the proof text of the puzzle") # pyright: ignore[reportUnusedVariable]
    # edit
    edit_parser = subparsers.add_parser("edit",parents=[opt_file_parser],help="edit or create a puzzle")
    edit_parser.add_argument("-t","--template",action="store_true",help="Start from a template")
    edit_parser.add_argument("-b","--blank",action="store_true",help="Start from blank (file not required)")


    args = parser.parse_args()

    if args.command == 'solve':
        solve(args.file,args.cont,args.headless)
    elif args.command == 'verify':
        verify(args.file)
    elif args.command == 'edit':
        if not args.file and not args.blank:
            edit_parser.error("file or blank is required")
        edit(args.file,args.blank,args.template)


if __name__ == '__main__':
    main()
