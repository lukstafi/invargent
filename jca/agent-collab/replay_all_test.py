"""Check replay-all.py's selection, environment, numeric driver and deadlines.

Uses temporary modules on PYTHONPATH so every case runs deterministically under
any interpreter replay-all.py accepts, whether or not the real packages are installed.
"""
from contextlib import nullcontext
import fcntl
import importlib.util
import os
from pathlib import Path
import re
import shlex
import shutil
import signal
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
REPLAY_ALL = HERE / "replay-all.py"
REQUIREMENTS = HERE / "requirements.txt"

if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))
import replay_support
replay_support.require_python(__file__, *replay_support.REPLAY_ALL_PYTHON)
import replay_test_support


def load_replay_all():
    spec = importlib.util.spec_from_file_location("replay_all_under_test", REPLAY_ALL)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def run_replay(args, stubs, *, script=REPLAY_ALL, path_override=None, cwd=HERE, relative_pythonpath=False, env=None):
    with TemporaryDirectory() as tmp:
        stub_dir = Path(tmp)
        for name, source in stubs.items():
            target = stub_dir / (name if name.endswith(".py") else f"{name}.py")
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_text(source, encoding="utf-8")
        child_env = dict(os.environ if env is None else env)
        child_env["PYTHONPATH"] = os.path.relpath(stub_dir, HERE) if relative_pythonpath else str(stub_dir)
        if path_override is not None:
            child_env["PATH"] = path_override
        return replay_test_support.run_python(
            [script, *args],
            cwd=cwd,
            env=child_env,
            label="replay-all.py",
        )


def missing_stub(module):
    return f'raise ModuleNotFoundError("No module named {module!r}", name={module!r})\n'


def reported_modules(stderr):
    first = stderr.splitlines()[0]
    _, tail = first.split(": ", 1)
    return tail


def test_numeric_driver_selection(replay_all):
    reviews = {"thesis-review-41.py", "thesis-review-43.py", "thesis-review-44.py"}
    neighbor = "thesis-review-43-guarded.py"
    wanted = (reviews | {neighbor}).__contains__
    compiler = Path("/fake/invargent")
    oracle = Path("/fake/NativeOracle.exe")
    for compiler_arg in (None, compiler):
        default, skipped_default = replay_all.plan_python_checks(compiler_arg, wanted)
        opted_in, skipped = replay_all.plan_python_checks(compiler_arg, wanted, numeric_driver=oracle)
        assert skipped == skipped_default, skipped
        assert reviews <= dict(default).keys(), default
        assert all("--driver" not in command for _, command in default), default
        assert opted_in == [
            (name, command + ["--driver", str(oracle)] if name in reviews else command)
            for name, command in default
        ], opted_in


def test_executable_options():
    # A bad path for either executable is a usage error, never a traceback (#973).
    with TemporaryDirectory() as tmp:
        tmp = Path(tmp)
        non_exec = tmp / "non_exec"
        non_exec.touch()
        executable = tmp / "invargent"
        executable.touch()
        executable.chmod(0o755)
        (tmp / "loop_a").symlink_to("loop_b")
        (tmp / "loop_b").symlink_to("loop_a")
        cases = {
            "missing": (tmp / "absent" / "invargent", "does not exist"),
            # A lenient resolve would collapse this to the executable beside it.
            "missing parent of ..": (tmp / "absent" / ".." / "invargent", "does not exist"),
            "not executable": (non_exec, "is not an executable file"),
            "symlink loop": (tmp / "loop_a", "cannot be resolved"),
        }
        for option in ("--compiler", "--numeric-driver"):
            for label, (path, expected) in cases.items():
                res = run_replay([option, str(path), "--only", "^thesis-review-41[.]py$"], {})
                where = (option, label, res.stderr)
                assert res.returncode == 2, where
                assert "Traceback" not in res.stderr, where
                assert f"error: {option} {expected}: " in res.stderr, where
                assert res.stdout == "", where


def stage_runner(stage):
    for source in (REPLAY_ALL, HERE / "replay_support.py", HERE / "replay_instrumented.py"):
        shutil.copyfile(source, stage / source.name)
    for module in ("z3", "sympy", "mpmath"):
        (stage / f"{module}.py").touch()


def test_numeric_driver_assertions_under_optimized_launcher():
    # Stage a replay that uses assertions like Review 44. Stub imports keep
    # this CLI control runnable in CI without the JCA Python environment.
    with TemporaryDirectory() as tmp:
        stage = Path(tmp)
        stage_runner(stage)
        (stage / "thesis-review-44.py").write_text(
            "import argparse, subprocess\n"
            "parser = argparse.ArgumentParser()\n"
            "parser.add_argument('--driver', required=True)\n"
            "args = parser.parse_args()\n"
            "out = subprocess.check_output([args.driver], text=True)\n"
            "assert out.splitlines() == ['sat unsat'], 'unexpected numeric answers'\n",
            encoding="utf-8",
        )
        oracle = stage / "empty-oracle"
        oracle.write_text("#!/bin/sh\nexit 0\n", encoding="utf-8")
        oracle.chmod(0o755)
        res = replay_test_support.run_python(
            [stage / REPLAY_ALL.name, "--numeric-driver", oracle, "--only", r"^thesis-review-44\.py$"],
            cwd=stage,
            env=dict(os.environ, PYTHONOPTIMIZE="1"),
            label="optimized replay-all.py",
        )
    assert res.returncode == 1, res
    assert "AssertionError: unexpected numeric answers" in res.stdout, res.stdout


def test_driver_deadline(*, outer, exit_on_term=False):
    with TemporaryDirectory() as tmp:
        stage = Path(tmp)
        stage_runner(stage)
        (stage / "driver.py").write_text("""
import fcntl
import os
from pathlib import Path
import subprocess
import sys

role = sys.argv[1] if len(sys.argv) > 1 else "driver"
early_exit = role == "driver" and Path("exit").exists()
with open(role + ".lock", "w") as lock, open("exit" if early_exit else "gate") as gate:
    fcntl.flock(lock, fcntl.LOCK_EX)
    if role == "driver":
        print("driver started", flush=True)
        child = subprocess.Popen([sys.executable, __file__, "child"],
                                 stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        if not early_exit:
            separate = subprocess.Popen([sys.executable, __file__, "separate"], start_new_session=True)
    Path(role + ".ready").touch()
    fcntl.flock(gate, fcntl.LOCK_SH)
    if early_exit:
        os._exit(0)
    if role == "driver":
        child.wait()
        separate.wait()
""", encoding="utf-8")
        (stage / "next.py").write_text('print("replay: next check ran")\n', encoding="utf-8")
        args = [stage / REPLAY_ALL.name, "--only", r"^(driver|next)\.py$",
                "--timeout", "60" if outer else "2"]
        roles = ("driver", "child") if exit_on_term else ("driver", "child", "separate")
        # The gate releases any survivors even when testing an unfixed runner.
        release = (stage / "exit").open("w") if exit_on_term else nullcontext()
        with release as exit_gate, (stage / "gate").open("w") as gate:
            fcntl.flock(gate, fcntl.LOCK_EX)
            if exit_on_term:
                fcntl.flock(exit_gate, fcntl.LOCK_EX)
            runner = replay_test_support.popen_python(args, cwd=stage, start_new_session=True)
            try:
                for role in roles:
                    replay_test_support.wait_for_file(stage / f"{role}.ready")
                    assert replay_test_support.is_lock_held(stage / f"{role}.lock"), role
                if outer:
                    runner.terminate()
                    if exit_on_term:
                        # EOF can coincide with SIGTERM while the child lives on.
                        fcntl.flock(exit_gate, fcntl.LOCK_UN)
                out, err = replay_test_support.finish_popen(runner, timeout=10)
                for role in roles:
                    replay_test_support.wait_for_lock_release(stage / f"{role}.lock")
            finally:
                replay_test_support.cleanup_popen(runner, kill_group=True)
        if outer:
            assert runner.returncode == -signal.SIGTERM, (runner.returncode, out, err)
            assert "next check ran" not in out, out
        else:
            assert runner.returncode == 1, (runner.returncode, out, err)
            assert "FAIL (no result within 2 s)" in out and "driver started" in out, out
            assert "next check ran" in out and "1 checks failed: driver.py" in out, out


def main():
    # All required modules missing: refuses up front without launching checks.
    all_missing = {mod: missing_stub(mod) for mod in ("z3", "sympy", "mpmath")}
    res = run_replay(["--only", r"^replay_support_test\.py$"], all_missing)
    assert res.returncode == 1, res
    assert res.stdout == "", res.stdout
    assert reported_modules(res.stderr) == "z3 (z3-solver), sympy, mpmath.", res.stderr
    for expected in ("~/.venvs/invargent-jca/bin/python3", shlex.quote(str(REQUIREMENTS))):
        assert expected in res.stderr, (expected, res.stderr)

    # An interpreter too old for a selected suite is named before the missing
    # modules. A selection without that suite keeps the lower floor.
    old = {"sitecustomize": "import sys\nsys.version_info = (3, 13, 0, 'final', 0)\n", **all_missing}
    for only in ([], ["--only", r"^replay_instrumented_test\.py$"]):
        res = run_replay(only, old)
        assert res.returncode == 1 and res.stdout == "", res
        assert res.stderr.startswith("replay_instrumented_test.py needs Python 3.13.4 or later"), res.stderr
        assert res.stderr.endswith(" is Python 3.13.0.\n"), res.stderr
    res = run_replay(["--only", r"^replay_support_test\.py$"], old)
    assert reported_modules(res.stderr) == "z3 (z3-solver), sympy, mpmath.", res.stderr

    # Only z3 missing: names only z3 in the missing-module list.
    only_z3_missing = {"z3": missing_stub("z3"), "sympy": "", "mpmath": ""}
    res = run_replay(["--only", r"^replay_support_test\.py$"], only_z3_missing)
    assert res.returncode == 1, res
    assert res.stdout == "", res.stdout
    assert reported_modules(res.stderr) == "z3 (z3-solver).", res.stderr

    # Only sympy missing: names only sympy in the missing-module list.
    only_sympy_missing = {"z3": "", "sympy": missing_stub("sympy"), "mpmath": ""}
    res = run_replay(["--only", r"^replay_support_test\.py$"], only_sympy_missing)
    assert res.returncode == 1, res
    assert res.stdout == "", res.stdout
    assert reported_modules(res.stderr) == "sympy.", res.stderr

    # Broken import (e.g. missing native library): reports the failure up front.
    broken_z3 = {"z3": "raise OSError('libz3 missing')\n", "sympy": "", "mpmath": ""}
    res = run_replay(["--only", r"^replay_support_test\.py$"], broken_z3)
    assert res.returncode == 1, res
    assert res.stdout == "", res.stdout
    assert "Failed to import Python module(s)" in res.stderr, res.stderr
    assert reported_modules(res.stderr) == "z3 (OSError: libz3 missing).", res.stderr

    # Incomplete package (missing submodule): reported as broken with the submodule name,
    # not collapsed to a missing top-level package.
    incomplete_sympy = {
        "z3": "",
        "sympy/__init__.py": "import sympy.release\n",
        "mpmath": "",
    }
    res = run_replay(["--only", r"^replay_support_test\.py$"], incomplete_sympy)
    assert res.returncode == 1, res
    assert res.stdout == "", res.stdout
    assert "Failed to import Python module(s)" in res.stderr, res.stderr
    assert "Missing Python module(s)" not in res.stderr, res.stderr
    assert reported_modules(res.stderr) == (
        "sympy (ModuleNotFoundError: No module named 'sympy.release')."
    ), res.stderr

    for pattern, reason in [
        ("[", "unterminated character set at position 0"),
        ("a{4294967296}", "the repetition number is too large"),
    ]:
        res = run_replay(["--only", pattern], all_missing, path_override="")
        assert res.returncode == 2, res
        assert "usage:" in res.stderr, res.stderr
        assert f"invalid --only regex: {reason}" in res.stderr, res.stderr
        assert "Traceback" not in res.stderr, res.stderr
        assert res.stdout == "", res.stdout

    # An unmatched filter fails before either Python imports or Lake setup.
    typo = r"^replay_suport_test\.py$"
    for flags, pattern, needs_lean in [
        ([], typo, False),
        (["--lean"], typo, False),
        ([], r"^missing\.lean$", False),
        ([], r"\.lean$", True),
        ([], r"^refined-datatypes/replay\.py$", True),
    ]:
        res = run_replay([*flags, "--only", pattern], all_missing, path_override="")
        assert res.returncode == 1, res
        assert f"--only matched no checks: {pattern}" in res.stderr, res.stderr
        assert ("require --lean" in res.stderr) == needs_lean, res.stderr
        assert res.stdout == "", res.stdout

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
    assert reported_modules(res.stderr) == "z3 (z3-solver).", res.stderr

    # Lean-only selection skips the Python import check and reaches the lake check.
    res = run_replay(["--lean", "--only", r"\.lean$"], all_missing, path_override="")
    assert res.returncode == 1, res
    assert "--lean needs `lake` on PATH" in res.stderr, res.stderr
    assert "Missing Python module" not in res.stderr, res.stderr

    # Selecting the nested refined-datatypes/replay.py under --lean triggers the Python import check.
    res = run_replay(["--lean", "--only", r"^refined-datatypes/replay\.py$"], all_missing, path_override="")
    assert res.returncode == 1, res
    assert res.stdout == "", res.stdout
    assert "Missing Python module(s)" in res.stderr, res.stderr
    assert reported_modules(res.stderr) == "z3 (z3-solver), sympy, mpmath.", res.stderr
    assert "--lean needs" not in res.stderr, res.stderr

    # All required modules importable (including via a relative PYTHONPATH resolved
    # from jca/agent-collab when launched from the repository root): runs the check.
    all_present = {"z3": "", "sympy": "", "mpmath": ""}
    res = run_replay(["--only", r"^replay_support_test\.py$"], all_present)
    assert res.returncode == 0, res
    assert "ok" in res.stdout and "replay_support_test.py" in res.stdout, res.stdout
    assert "0 checks failed." in res.stdout, res.stdout

    res = run_replay(
        ["--only", r"^replay_support_test\.py$"],
        all_present,
        cwd=HERE.parent.parent,
        relative_pythonpath=True,
    )
    assert res.returncode == 0, res
    assert "ok" in res.stdout and "replay_support_test.py" in res.stdout, res.stdout
    assert "0 checks failed." in res.stdout, res.stdout

    # Relative PYTHONPATH also resolves from jca/agent-collab when shadowing installed packages.
    res = run_replay(
        ["--only", r"^replay_support_test\.py$"],
        only_z3_missing,
        cwd=HERE.parent.parent,
        relative_pythonpath=True,
    )
    assert res.returncode == 1, res
    assert res.stdout == "", res.stdout
    assert reported_modules(res.stderr) == "z3 (z3-solver).", res.stderr

    # Keep REQUIRED_MODULES in sync with requirements.txt and keep helper modules out of checks.
    replay_all = load_replay_all()
    assert "replay_test_support.py" in replay_all.SELF
    planned_helper, skipped_helper = replay_all.plan_python_checks(
        None, lambda n: n == "replay_test_support.py"
    )
    assert planned_helper == [] and skipped_helper == [], (planned_helper, skipped_helper)
    pinned = set()
    for line in REQUIREMENTS.read_text(encoding="utf-8").splitlines():
        line = line.split("#", 1)[0].strip()
        if not line:
            continue
        pinned.add(re.split(r"[=<>!~; ]", line, maxsplit=1)[0])
    declared = {pkg for _, pkg in replay_all.REQUIRED_MODULES}
    assert pinned == declared, f"requirements.txt {pinned} != REQUIRED_MODULES {declared}"
    test_numeric_driver_selection(replay_all)
    test_executable_options()
    test_numeric_driver_assertions_under_optimized_launcher()
    test_driver_deadline(outer=True)
    test_driver_deadline(outer=True, exit_on_term=True)
    test_driver_deadline(outer=False)

    # Negative control: a child that leaks an open file exits 0, yet run_replay
    # fails on the ResourceWarning line emitted by the finalizer.
    with TemporaryDirectory() as leak_tmp:
        clean_script = Path(leak_tmp) / "clean.py"
        clean_script.write_text(
            "with open(__file__, encoding='utf-8'):\n    pass\n",
            encoding="utf-8",
        )
        leaking_script = Path(leak_tmp) / "leaking.py"
        leaking_script.write_text(
            "leaked = open(__file__, encoding='utf-8')\ndel leaked\n",
            encoding="utf-8",
        )
        custom_env = {k: v for k, v in os.environ.items() if k != "PYTHONWARNINGS"}
        custom_env_before = dict(custom_env)
        res = run_replay([], {}, script=clean_script, env=custom_env)
        assert res.returncode == 0, res
        assert custom_env == custom_env_before, "run_replay mutated caller env"
        for label, call_env in (
            ("default env", None),
            ("env without PYTHONWARNINGS", custom_env),
            (
                "env ignoring ResourceWarning",
                dict(custom_env, PYTHONWARNINGS="ignore::ResourceWarning"),
            ),
        ):
            try:
                run_replay([], {}, script=leaking_script, env=call_env)
            except AssertionError as exc:
                assert replay_test_support.UNCLOSED_FILE_PREFIX in str(exc), (label, exc)
            else:
                raise AssertionError(
                    f"run_replay did not fail on a leaking child ({label})"
                )

    print("Replay checks passed for imports, deadlines, numeric-driver selection, "
          "executable-option usage errors, "
          "assertions under an optimized launcher, and --only diagnostics "
          "(invalid regex, empty selection and missing --lean).")


if __name__ == "__main__":
    main()
