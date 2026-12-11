"""Check replay-all.py's up-front Python environment check.

Uses temporary modules on PYTHONPATH so every case runs deterministically under
any Python 3 interpreter, whether or not the real packages are installed.
"""
import importlib.util
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
REPLAY_ALL = HERE / "replay-all.py"
REQUIREMENTS = HERE / "requirements.txt"


def load_replay_all():
    spec = importlib.util.spec_from_file_location("replay_all_under_test", REPLAY_ALL)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def run_replay(args, stubs, *, path_override=None):
    with TemporaryDirectory() as tmp:
        stub_dir = Path(tmp)
        for name, source in stubs.items():
            (stub_dir / f"{name}.py").write_text(source, encoding="utf-8")
        env = dict(os.environ)
        env["PYTHONPATH"] = str(stub_dir)
        if path_override is not None:
            env["PATH"] = path_override
        return subprocess.run(
            [sys.executable, str(REPLAY_ALL), *args],
            cwd=HERE, env=env, text=True, capture_output=True,
        )


def missing_stub(module):
    return f'raise ModuleNotFoundError("No module named {module!r}", name={module!r})\n'


def main():
    # All required modules missing: refuses up front without launching checks.
    all_missing = {mod: missing_stub(mod) for mod in ("z3", "sympy", "mpmath")}
    res = run_replay(["--only", r"^replay_support_test\.py$"], all_missing)
    assert res.returncode == 1, res
    assert res.stdout == "", res.stdout
    for expected in ("z3 (z3-solver)", "sympy", "mpmath",
                     "~/.venvs/invargent-jca/bin/python3",
                     "jca/agent-collab/requirements.txt"):
        assert expected in res.stderr, (expected, res.stderr)

    # Only z3 missing: names z3 and does not claim sympy or mpmath are missing.
    only_z3_missing = {"z3": missing_stub("z3"), "sympy": "", "mpmath": ""}
    res = run_replay(["--only", r"^replay_support_test\.py$"], only_z3_missing)
    assert res.returncode == 1, res
    assert res.stdout == "", res.stdout
    assert "z3 (z3-solver)" in res.stderr, res.stderr
    assert "sympy" not in res.stderr.splitlines()[0], res.stderr
    assert "mpmath" not in res.stderr.splitlines()[0], res.stderr

    # Only sympy missing: names sympy on the missing-modules line.
    only_sympy_missing = {"z3": "", "sympy": missing_stub("sympy"), "mpmath": ""}
    res = run_replay(["--only", r"^replay_support_test\.py$"], only_sympy_missing)
    assert res.returncode == 1, res
    assert res.stdout == "", res.stdout
    first = res.stderr.splitlines()[0]
    assert "sympy" in first and "z3" not in first and "mpmath" not in first, res.stderr

    # Broken import (e.g. missing native library): reports the failure up front.
    broken_z3 = {"z3": "raise OSError('libz3 missing')\n", "sympy": "", "mpmath": ""}
    res = run_replay(["--only", r"^replay_support_test\.py$"], broken_z3)
    assert res.returncode == 1, res
    assert res.stdout == "", res.stdout
    assert "Failed to import Python module(s)" in res.stderr, res.stderr
    assert "z3 (OSError: libz3 missing)" in res.stderr, res.stderr

    # Only skipped drivers selected (no --compiler): does not fail on imports.
    res = run_replay(["--only", r"^thesis-review-61\.py$"], all_missing)
    assert res.returncode == 0, res
    assert "skipped" in res.stdout and "thesis-review-61.py (needs --compiler)" in res.stdout, res.stdout
    assert "0 checks failed." in res.stdout, res.stdout

    # Driver selected with --compiler when z3 is missing: refuses before launching it.
    with TemporaryDirectory() as bin_tmp:
        fake_compiler = Path(bin_tmp) / "invargent"
        fake_compiler.write_text("#!/bin/sh\nexit 99\n", encoding="utf-8")
        fake_compiler.chmod(0o755)
        res = run_replay(
            ["--compiler", str(fake_compiler), "--revision", "0000000",
             "--only", r"^thesis-review-49\.py$"],
            only_z3_missing,
        )
    assert res.returncode == 1, res
    assert res.stdout == "", res.stdout
    assert "z3 (z3-solver)" in res.stderr, res.stderr

    # Lean-only selection skips the Python import check and reaches the lake check.
    res = run_replay(["--lean", "--only", r"\.lean$"], all_missing, path_override="")
    assert res.returncode == 1, res
    assert "--lean needs `lake` on PATH" in res.stderr, res.stderr
    assert "Missing Python module" not in res.stderr, res.stderr

    # All required modules importable: proceeds and runs the selected check.
    all_present = {"z3": "", "sympy": "", "mpmath": ""}
    res = run_replay(["--only", r"^replay_support_test\.py$"], all_present)
    assert res.returncode == 0, res
    assert "ok" in res.stdout and "replay_support_test.py" in res.stdout, res.stdout
    assert "0 checks failed." in res.stdout, res.stdout

    # Keep REQUIRED_MODULES in sync with requirements.txt.
    replay_all = load_replay_all()
    pinned = set()
    for line in REQUIREMENTS.read_text(encoding="utf-8").splitlines():
        line = line.split("#", 1)[0].strip()
        if not line:
            continue
        pinned.add(re.split(r"[=<>!~; ]", line, maxsplit=1)[0])
    declared = {pkg for _, pkg in replay_all.REQUIRED_MODULES}
    assert pinned == declared, f"requirements.txt {pinned} != REQUIRED_MODULES {declared}"

    print("Up-front import checks pass on missing, partial, broken, skipped, lean-only and ready environments.")


if __name__ == "__main__":
    main()
