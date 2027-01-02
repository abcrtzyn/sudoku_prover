from __future__ import annotations

from pathlib import Path
import subprocess
import sys


REPO_ROOT = Path(__file__).resolve().parent.parent


def _is_template(path: Path) -> bool:
    with path.open(encoding="utf-8") as puzzle_file:
        for line in puzzle_file:
            words = line.split()
            if words:
                return words[0] == "TEMPLATE"
    return False


def main() -> None:
    puzzle_files = sorted((REPO_ROOT / "Puzzles").glob("**/*.suko"))
    if not puzzle_files:
        print("No .suko files found under Puzzles/", file=sys.stderr)
        raise SystemExit(1)

    checked = 0
    passed = 0
    failed = 0
    for puzzle_file in puzzle_files:
        relative_path = puzzle_file.relative_to(REPO_ROOT)
        if _is_template(puzzle_file):
            print(f"Skipping template: {relative_path}")
            continue

        print(f"Verifying puzzle: {relative_path}", flush=True)
        checked += 1
        result = subprocess.run(
            ["sudoku", "verify", str(relative_path)],
            cwd=REPO_ROOT,
            check=False,
        )
        if result.returncode == 0:
            passed += 1
        else:
            failed += 1
            print(
                f"Verification failed ({result.returncode}): {relative_path}",
                file=sys.stderr,
            )

    if checked == 0:
        print("No non-template .suko files found under Puzzles/", file=sys.stderr)
        raise SystemExit(1)

    print(f"Verified {passed} of {checked} puzzle(s).")
    if failed:
        print(f"{failed} puzzle(s) failed verification.", file=sys.stderr)
        raise SystemExit(1)
