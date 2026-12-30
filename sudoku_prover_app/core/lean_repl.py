import os
from pathlib import Path
import tempfile
from typing import Any, Dict, List, cast
import leanclient as lc  # pyright: ignore[reportMissingTypeStubs]
from sudoku_prover_app.core.core_types import LeanCheckError, LeanCheckResult, LeanDiagnostic

# temp dir from the lean project path
TEMP_DIR = ".lean_temp"



def get_temp_file(project_root: Path | str):
    """Creates a tempfile at [projoct_root]/[TEMP_DIR] and returns the relative path from cwd"""
    temp_dir = os.path.join(project_root, TEMP_DIR)
    os.makedirs(temp_dir, exist_ok=True)
    
    fd, path = tempfile.mkstemp(suffix=".lean", dir=temp_dir)
    os.close(fd) # close the handle, don't need it
    return path


def clear_temp_file(project_root: Path | str, file_path: Path | str):
    """Removes the tempfile given by file_path, then tries to remove the temp dir if there are no other files in the temp dir"""
    if os.path.exists(file_path):
        os.remove(file_path)
        
    temp_dir = os.path.join(project_root, TEMP_DIR)
    try:
        if os.path.exists(temp_dir) and not os.listdir(temp_dir):
            os.rmdir(temp_dir)
    except OSError:
        # Directory not empty, other instances are still running
        pass


class LeanLspRepl:
    def __init__(self, project_path: Path | str):
        self.project_path = project_path
        self.file_path = None

        self._client: lc.LeanLSPClient | None = None
        self._sfc: lc.SingleFileClient | None = None
        self.full_text: None = None
    
    @property
    def client(self) -> lc.LeanLSPClient:
        if self._client is None:
            raise RuntimeError(f"Session not active, please use with block or open method")
        return self._client

    @property
    def sfc(self) -> lc.SingleFileClient:
        if self._sfc is None:
            raise RuntimeError(f"Session not active, please use with block or open method")
        return self._sfc


    def open(self):
        """Create a temp file to work in"""
        self.file_path = get_temp_file(self.project_path)
        self._client = lc.LeanLSPClient(self.project_path) # pyright: ignore[reportArgumentType]
        self._sfc = self.client.create_file_client(os.path.relpath(self.file_path, self.project_path))
        self.sfc.open_file()
        return self
    
    def close(self):
        """Close the class and the temp file"""
        if self.client:
            self.client.close()
        if self.file_path is not None:
            clear_temp_file(self.project_path,self.file_path)
            
    
    def __enter__(self):
        return self.open()

    def __exit__(self, exc_type, exc_val, exc_tb): # pyright: ignore[reportMissingParameterType, reportUnknownParameterType]
        self.close()

    def check_code(self, full_text: str) -> LeanCheckResult:
        """Check a document and return goals and diagnostics, raising typed Lean errors."""
        # send the full text to the server
        self.sfc.update_file_content(full_text)
        
        line_num = full_text.count('\n')
        col_num = 0

        # get the current goals if there is any
        if g := cast(Dict[str,Any] | None, self.sfc.get_goal(line_num,col_num)): # pyright: ignore[reportUnknownMemberType]
            goals = cast(List[str],g['goals'])
        else:
            goals = []
        
        # Check diagnostics (errors)
        diagnostics = self.sfc.get_diagnostics()
        diags = cast(List[Dict[str,Any]],diagnostics.diagnostics) # pyright: ignore[reportUnknownMemberType]
        
        real_diags: List[LeanDiagnostic] = []
        errors: List[LeanDiagnostic] = []
        for diag in diags: # pyright: ignore[reportUnknownVariableType]
            message = cast(str,diag['message'])
            severity = cast(int,diag['severity'])
            unsolved_goal = 'leanTags' in diag and diag['leanTags'][0] == 1
            
            if unsolved_goal:
                continue
            if message.startswith('unexpected end of input'):
                continue
            diagnostic = LeanDiagnostic.from_payload(diag)
            real_diags.append(diagnostic)
            if severity == 1:
                errors.append(diagnostic)

        if errors:
            print('========')
            print(full_text)
            print('========')
            raise LeanCheckError(errors)

        return LeanCheckResult(goals, real_diags)

def main():
    """test function for this class using just a command line interface"""
    history: List[str] = []

    with LeanLspRepl(".") as repl:
        print('repl tester, exit exits and undo removes the last entered command\n')

        while True:
            cmd = input("lean> ")
            if cmd == "exit": break
            if cmd == "undo":
                if len(history) > 2:
                    history.pop()
            else:
                history.append(cmd)
            

            print(repl.check_code('\n'.join(history) + '\n'))



if __name__ == "__main__":
    main()
