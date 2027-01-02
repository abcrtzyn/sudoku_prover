from pathlib import Path
from types import SimpleNamespace

import pytest

from sudoku_prover_app import puzzle_bank


def test_main_skips_templates_and_continues_after_failed_puzzles(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
) -> None:
    puzzles = tmp_path / "Puzzles"
    puzzles.mkdir()
    (puzzles / "template.suko").write_text("TEMPLATE\n", encoding="utf-8")
    (puzzles / "first.suko").write_text("METADATA\n", encoding="utf-8")
    (puzzles / "second.suko").write_text("DEFINITION\n", encoding="utf-8")
    calls: list[list[str]] = []

    def fake_run(command: list[str], cwd: Path, check: bool) -> SimpleNamespace:
        calls.append(command)
        return SimpleNamespace(returncode=2 if command[-1].endswith("second.suko") else 0)

    monkeypatch.setattr(puzzle_bank, "REPO_ROOT", tmp_path)
    monkeypatch.setattr(puzzle_bank.subprocess, "run", fake_run)

    with pytest.raises(SystemExit) as raised:
        puzzle_bank.main()

    assert raised.value.code == 1
    assert calls == [
        ["sudoku", "verify", "Puzzles/first.suko"],
        ["sudoku", "verify", "Puzzles/second.suko"],
    ]
    assert "Skipping template: Puzzles/template.suko" in capsys.readouterr().out


def test_main_rejects_a_bank_with_only_templates(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    puzzles = tmp_path / "Puzzles"
    puzzles.mkdir()
    (puzzles / "template.suko").write_text("TEMPLATE\n", encoding="utf-8")
    monkeypatch.setattr(puzzle_bank, "REPO_ROOT", tmp_path)

    with pytest.raises(SystemExit) as raised:
        puzzle_bank.main()

    assert raised.value.code == 1
