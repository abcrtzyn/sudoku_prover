#!/usr/bin/env bash
set -euo pipefail

repo_root="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$repo_root"

found=0
checked=0
passed=0
failed=0
while IFS= read -r -d '' puzzle; do
    found=1
    first_word="$(awk 'NF { print $1; exit }' "$puzzle")"
    if [[ "$first_word" == "TEMPLATE" ]]; then
        printf 'Skipping template: %s\n' "$puzzle"
        continue
    fi

    printf 'Verifying puzzle: %s\n' "$puzzle"
    checked=$((checked + 1))
    if sudoku verify "$puzzle"; then
        passed=$((passed + 1))
    else
        status=$?
        failed=$((failed + 1))
        printf 'Verification failed (%d): %s\n' "$status" "$puzzle" >&2
    fi
done < <(find Puzzles -type f -name '*.suko' -print0)

if ((found == 0)); then
    echo "No .suko files found under Puzzles/" >&2
    exit 1
fi

if ((checked == 0)); then
    echo "No non-template .suko files found under Puzzles/" >&2
    exit 1
fi

printf 'Verified %d of %d puzzle(s).\n' "$passed" "$checked"
if ((failed > 0)); then
    printf '%d puzzle(s) failed verification.\n' "$failed" >&2
    exit 1
fi
