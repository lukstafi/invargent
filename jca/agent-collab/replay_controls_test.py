"""Self-contained tests for replay_controls.py.

Uses a stand-in Python compiler and stand-in drivers to test every injection mode,
targeting rule, fail-closed error, Python `.ml` write audit hook, `ocaml` shim,
`--check-timeout` forwarding, `--strict`, and `--base`/`--compare-base` via `git archive`.
"""
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
REPLAY_CONTROLS = HERE / "replay_controls.py"
REPLAY_SUPPORT = HERE / "replay_support.py"
REPLAY_ALL = HERE / "replay-all.py"

if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))
import replay_controls

STANDIN_COMPILER = '''#!/usr/bin/env python3
import json
import os
from pathlib import Path
import sys

args = sys.argv[1:]
trace_file = os.environ.get("STANDIN_COMPILER_TRACE")
if trace_file:
    with open(trace_file, "a", encoding="utf-8") as handle:
        handle.write(json.dumps(args) + "\\n")

if "-help" in args:
    print("standin invargent help")
    sys.exit(0)

gadt = Path([a for a in args if a.endswith(".gadt")][-1])
text = gadt.read_text(encoding="utf-8")
if "FAIL_COMPILE" in text:
    print("forced compile failure", file=sys.stderr)
    sys.exit(2)

gadt.with_suffix(".gadti").write_text(f"val {gadt.stem} : int\\n", encoding="utf-8")
if "-no_ml" not in args:
    gadt.with_suffix(".ml").write_text(f"let {gadt.stem} = 1\\n", encoding="utf-8")
sys.exit(0)
'''

FIXED_DRIVER = '''"""Stand-in fixed driver."""
import replay_support
replay_support.guard(__name__, __file__, revision="abcdef0", compiler="--compiler")
import argparse
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory


def run_one(exe, work, name, body, *, ml=True):
    path = work / f"{name}.gadt"
    path.write_text(body, encoding="utf-8")
    path.with_suffix(".gadti").unlink(missing_ok=True)
    if ml:
        path.with_suffix(".ml").unlink(missing_ok=True)
    flags = ["-full_annot", "-overwrite_ml"] if ml else ["-no_ml"]
    res = subprocess.run([exe, *flags, path], text=True, capture_output=True, timeout=1)
    if res.returncode:
        raise RuntimeError(f"{name} failed (rc={res.returncode})")
    else:
        if ml:
            ml_path = path.with_suffix(".ml")
            assert ml_path.exists(), ("no OCaml export", res.stdout)
            if ml_path.exists():
                subprocess.run(["ocaml", str(ml_path)], text=True, capture_output=True, check=True, timeout=15)
                probe = ml_path.read_text(encoding="utf-8") + f"\\nlet () = assert ({name} = 1)\\n"
                subprocess.run(["ocaml", "-stdin"], input=probe, text=True, capture_output=True, check=True, timeout=15)
        return path.with_suffix(".gadti").read_text(encoding="utf-8")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--compiler", type=Path, required=True)
    parser.add_argument("--fail-alpha", action="store_true")
    parser.add_argument("--expect-check-timeout", type=str)
    args = parser.parse_args()
    exe = args.compiler.resolve(strict=True)
    assert replay_support.sorted_indices(exe) is True
    if args.expect_check_timeout is not None:
        assert os.environ.get("JCA_CHECK_TIMEOUT_MS") == args.expect_check_timeout
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        run_one(exe, work, "alpha", "ok", ml=False)
        run_one(exe, work, "alpha", "FAIL_COMPILE" if args.fail_alpha else "ok", ml=True)
        run_one(exe, work, "beta", "ok", ml=True)
    print("standin fixed driver finished")


if __name__ == "__main__":
    main()
'''

BUGGY_BASE_DRIVER = '''"""Stand-in buggy base driver (appends to .ml, runs probe after beta, continues past timeout raise)."""
import replay_support
replay_support.guard(__name__, __file__, revision="abcdef0", compiler="--compiler")
import argparse
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory


def run_one(exe, work, name, *, ml=True):
    path = work / f"{name}.gadt"
    path.write_text("ok", encoding="utf-8")
    flags = ["-full_annot", "-overwrite_ml"] if ml else ["-no_ml"]
    res = subprocess.run([exe, *flags, path], text=True, capture_output=True, timeout=1)
    if res.returncode:
        raise RuntimeError(f"{name} failed (rc={res.returncode})")
    if ml:
        subprocess.run(["ocaml", str(path.with_suffix(".ml"))], text=True, capture_output=True, check=True, timeout=15)
    return path.with_suffix(".gadti").read_text(encoding="utf-8")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--compiler", type=Path, required=True)
    args = parser.parse_args()
    exe = args.compiler.resolve(strict=True)
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        run_one(exe, work, "alpha", ml=False)
        run_one(exe, work, "alpha", ml=True)
        run_one(exe, work, "beta", ml=True)
        # Bug: appends directly to alpha.ml after beta compiled, charging a missing/broken
        # alpha.ml to beta in report mode.
        alpha_ml = work / "alpha.ml"
        with open(alpha_ml, "a", encoding="utf-8") as handle:
            handle.write("\\nlet () = assert (alpha = 1)\\n")
        subprocess.run(["ocaml", str(alpha_ml)], text=True, capture_output=True, check=True, timeout=15)
    print("standin buggy driver finished")


if __name__ == "__main__":
    main()
'''

AUDIT_DRIVER = '''"""Stand-in driver exercising every Python writable `.ml` operation and read-only opens."""
import replay_support
replay_support.guard(__name__, __file__, revision="abcdef0", compiler="positional")
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

exe = Path(sys.argv[1]).resolve(strict=True)
with TemporaryDirectory() as tmp:
    work = Path(tmp)
    src = work / "audit_case.gadt"
    src.write_text("ok", encoding="utf-8")
    res = subprocess.run([exe, "-overwrite_ml", src], text=True, capture_output=True, check=True)
    ml = src.with_suffix(".ml")
    # Read-only opens must NOT be logged.
    assert ml.read_text(encoding="utf-8").startswith("let audit_case")
    fd_ro = os.open(ml, os.O_RDONLY)
    os.close(fd_ro)
    # Writable opens, rename, and truncate MUST be logged.
    with open(ml, "a", encoding="utf-8") as handle:
        handle.write("\\n")
    with open(ml, "r+", encoding="utf-8") as handle:
        handle.read()
    fd_wo = os.open(ml, os.O_WRONLY)
    os.close(fd_wo)
    staged = work / "staged.tmp"
    staged.write_text("let audit_case = 1\\n", encoding="utf-8")
    os.replace(staged, ml)
    os.truncate(ml, 10)
print("audit driver finished")
'''


def run_cli(args, *, cwd=HERE, env=None):
    return subprocess.run(
        [sys.executable, str(REPLAY_CONTROLS), *args],
        cwd=cwd,
        env=env,
        text=True,
        capture_output=True,
    )


def test_modes_and_targeting(work, compiler, fixed_driver):
    # 1. Baseline none mode: 3 compiles, 4 ocaml runs, 0 writable .ml opens.
    res = run_cli(["--compiler", str(compiler), "--mode", "none", "--json", str(fixed_driver)])
    assert res.returncode == 0, res.stdout + res.stderr
    data = json.loads(res.stdout)
    assert len(data["compiles"]) == 3, data
    assert data["injected"] == [], data
    assert len(data["ocaml_runs"]) == 4, data["ocaml_runs"]
    assert all(r["returncode"] == 0 for r in data["ocaml_runs"]), data["ocaml_runs"]
    assert [r["stdin"] for r in data["ocaml_runs"]] == [False, True, False, True], data["ocaml_runs"]
    assert data["ml_writes"] == [], data["ml_writes"]
    assert data["report"] is not None, data
    assert all(p["status"] == "same" for p in data["report"]["programs"]), data["report"]

    # 2. reject targeted by program + option: skips alpha -no_ml, rejects alpha -overwrite_ml.
    res = run_cli([
        "--compiler", str(compiler),
        "--mode", "reject",
        "--program", "alpha",
        "--option", "-overwrite_ml",
        "--occurrence", "1",
        "--json",
        str(fixed_driver),
    ])
    assert res.returncode == 0, res.stdout + res.stderr
    data = json.loads(res.stdout)
    assert len(data["injected"]) == 1, data["injected"]
    inj = data["injected"][0]
    assert inj["compile_index"] == 2 and inj["program"] == "alpha" and inj["injected_ok"] is True, inj
    assert inj["compiler_returncode"] is None and inj["exit_code"] == 1, inj
    assert len(data["ocaml_runs"]) == 2, data["ocaml_runs"]
    assert data["ml_writes"] == [], data["ml_writes"]
    statuses = [(p["label"], p["status"]) for p in data["report"]["programs"]]
    assert statuses[0][1] == "same" and statuses[1][1] == "differs" and statuses[2][1] == "same", statuses

    # 3. reject with filename (.gadt) and --occurrence all matches both alpha compiles.
    res = run_cli([
        "--compiler", str(compiler),
        "--mode", "reject",
        "--program", "alpha.gadt",
        "--occurrence", "all",
        "--json",
        str(fixed_driver),
    ])
    assert res.returncode == 0, res.stdout + res.stderr
    data = json.loads(res.stdout)
    assert [c["compile_index"] for c in data["injected"]] == [1, 2], data["injected"]

    # 4. export: moves .ml to .ml.failed, keeps .gadti, exits non-zero.
    res = run_cli([
        "--compiler", str(compiler),
        "--mode", "export",
        "--program", "alpha",
        "--option", "-overwrite_ml",
        "--json",
        str(fixed_driver),
    ])
    assert res.returncode == 0, res.stdout + res.stderr
    data = json.loads(res.stdout)
    assert len(data["injected"]) == 1 and data["injected"][0]["injected_ok"] is True, data["injected"]
    assert data["injected"][0]["gadti_existed"] is True and data["injected"][0]["exit_code"] == 1, data["injected"]
    assert len(data["ocaml_runs"]) == 2, data["ocaml_runs"]
    assert data["ml_writes"] == [], data["ml_writes"]

    # 5. tamper (default stdin): file ocaml succeeds, stdin ocaml exits 3, charged to alpha.
    res = run_cli([
        "--compiler", str(compiler),
        "--mode", "tamper",
        "--program", "alpha",
        "--option", "-overwrite_ml",
        "--json",
        str(fixed_driver),
    ])
    assert res.returncode == 0, res.stdout + res.stderr
    data = json.loads(res.stdout)
    assert len(data["injected"]) == 1 and data["injected"][0]["injected_ok"] is True, data["injected"]
    assert [(r["stdin"], r["returncode"]) for r in data["ocaml_runs"]] == [
        (False, 0), (True, 3), (False, 0), (True, 0),
    ], data["ocaml_runs"]
    assert data["ml_writes"] == [], data["ml_writes"]
    differing = [p for p in data["report"]["programs"] if p["status"] == "differs"]
    assert len(differing) == 1 and "alpha" in differing[0]["label"], differing
    assert any("ocaml exited with 3" in d for d in differing[0]["differences"]), differing

    # 6. tamper (--tamper-on always --tamper-exit-code 7): both file and stdin ocaml exit 7.
    res = run_cli([
        "--compiler", str(compiler),
        "--mode", "tamper",
        "--tamper-on", "always",
        "--tamper-exit-code", "7",
        "--program", "alpha",
        "--option", "-overwrite_ml",
        "--json",
        str(fixed_driver),
    ])
    assert res.returncode == 0, res.stdout + res.stderr
    data = json.loads(res.stdout)
    assert [(r["stdin"], r["returncode"]) for r in data["ocaml_runs"]] == [
        (False, 7), (True, 7), (False, 0), (True, 0),
    ], data["ocaml_runs"]
    differing = [p for p in data["report"]["programs"] if p["status"] == "differs"]
    assert len(differing) == 1 and any("ocaml exited with 7" in d for d in differing[0]["differences"]), differing

    # 7. stall: writes outputs, blocks past 1s timeout, fixed driver runs 0 ocaml probes for alpha.
    res = run_cli([
        "--compiler", str(compiler),
        "--mode", "stall",
        "--program", "alpha",
        "--option", "-overwrite_ml",
        "--json",
        str(fixed_driver),
    ])
    assert res.returncode == 0, res.stdout + res.stderr
    data = json.loads(res.stdout)
    assert len(data["injected"]) == 1, data["injected"]
    inj = data["injected"][0]
    assert inj["injected_ok"] is True and inj["stalled"] is True, inj
    assert inj["ml_existed"] is True and inj["gadti_existed"] is True, inj
    assert len(data["ocaml_runs"]) == 2, data["ocaml_runs"]
    differing = [p for p in data["report"]["programs"] if p["status"] == "differs"]
    assert len(differing) == 1 and any("no answer within 1 s" in d for d in differing[0]["differences"]), differing

    # 8. drop: removes .ml after exit 0, driver asserts "no OCaml export" on alpha.
    res = run_cli([
        "--compiler", str(compiler),
        "--mode", "drop",
        "--program", "alpha",
        "--option", "-overwrite_ml",
        "--json",
        str(fixed_driver),
    ])
    assert res.returncode == 0, res.stdout + res.stderr
    data = json.loads(res.stdout)
    assert len(data["injected"]) == 1 and data["injected"][0]["injected_ok"] is True, data["injected"]
    assert len(data["ocaml_runs"]) == 2, data["ocaml_runs"]
    differing = [p for p in data["report"]["programs"] if p["status"] == "differs"]
    assert len(differing) == 1 and any("no OCaml export" in d for d in differing[0]["differences"]), differing


def test_fail_closed_errors(work, compiler, fixed_driver):
    # Missed target (nonexistent program) -> exit 2 with observed compiles named.
    res = run_cli([
        "--compiler", str(compiler),
        "--mode", "reject",
        "--program", "does_not_exist",
        "--json",
        str(fixed_driver),
    ])
    assert res.returncode == 2, (res.returncode, res.stdout, res.stderr)
    data = json.loads(res.stdout)
    assert any("matched 0 compiles" in e and "alpha.gadt" in e for e in data["errors"]), data["errors"]

    # Out-of-range occurrence -> exit 2.
    res = run_cli([
        "--compiler", str(compiler),
        "--mode", "reject",
        "--program", "alpha",
        "--option", "-overwrite_ml",
        "--occurrence", "2",
        "--json",
        str(fixed_driver),
    ])
    assert res.returncode == 2, (res.returncode, res.stdout, res.stderr)
    data = json.loads(res.stdout)
    assert any("matched 0 compiles" in e for e in data["errors"]), data["errors"]

    # drop hitting a -no_ml compile -> exit 2 instead of silently pretending it dropped.
    res = run_cli([
        "--compiler", str(compiler),
        "--mode", "drop",
        "--program", "alpha",
        "--occurrence", "1",
        "--json",
        str(fixed_driver),
    ])
    assert res.returncode == 2, (res.returncode, res.stdout, res.stderr)
    data = json.loads(res.stdout)
    assert any("-no_ml" in e for e in data["errors"]), data["errors"]

    # export hitting a compile where the real compiler failed -> exit 2.
    res = run_cli([
        "--compiler", str(compiler),
        "--mode", "export",
        "--program", "alpha",
        "--option", "-overwrite_ml",
        "--driver-arg", "--fail-alpha",
        "--json",
        str(fixed_driver),
    ])
    assert res.returncode == 2, (res.returncode, res.stdout, res.stderr)
    data = json.loads(res.stdout)
    assert any("compiler exited with 2" in e for e in data["errors"]), data["errors"]


def test_audit_hook(work, compiler):
    driver = work / "audit_driver.py"
    driver.write_text(AUDIT_DRIVER, encoding="utf-8")
    res = run_cli(["--compiler", str(compiler), "--mode", "none", "--json", str(driver)])
    assert res.returncode == 0, res.stdout + res.stderr
    data = json.loads(res.stdout)
    events = [(w["event"], w["filename"], w["mode"]) for w in data["ml_writes"]]
    assert len(events) == 5, events
    assert ("open", "audit_case.ml", "a") in events, events
    assert ("open", "audit_case.ml", "r+") in events, events
    assert ("open", "audit_case.ml", None) in events, events
    assert ("os.rename", "audit_case.ml", None) in events, events
    assert ("os.truncate", "audit_case.ml", None) in events, events


def test_check_timeout_and_strict(work, compiler, fixed_driver):
    trace_file = work / "compiler_trace.jsonl"
    env = dict(os.environ, STANDIN_COMPILER_TRACE=str(trace_file))
    res = run_cli([
        "--compiler", str(compiler),
        "--mode", "reject",
        "--program", "alpha",
        "--option", "-overwrite_ml",
        "--check-timeout", "60000",
        "--driver-arg", "--expect-check-timeout",
        "--driver-arg", "60000",
        "--json",
        str(fixed_driver),
    ], env=env)
    assert res.returncode == 0, res.stdout + res.stderr
    calls = [json.loads(line) for line in trace_file.read_text(encoding="utf-8").splitlines()]
    help_calls = [c for c in calls if "-help" in c]
    compile_calls = [c for c in calls if any(a.endswith(".gadt") for a in c)]
    assert help_calls and all("-check_timeout" not in c for c in help_calls), help_calls
    assert len(compile_calls) == 2, compile_calls
    assert all(c[:2] == ["-check_timeout", "60000"] for c in compile_calls), compile_calls

    # --strict leaves JCA_COMPILER_REVISION unset so injected failure exits driver with 1,
    # while replay_controls exits 0 (harness itself succeeded).
    res = run_cli([
        "--compiler", str(compiler),
        "--mode", "reject",
        "--program", "alpha",
        "--option", "-overwrite_ml",
        "--strict",
        "--json",
        str(fixed_driver),
    ])
    assert res.returncode == 0, res.stdout + res.stderr
    data = json.loads(res.stdout)
    assert data["revision"] is None and data["returncode"] == 1 and data["report"] is None, data


def test_git_base_and_compare_base(work, compiler):
    repo = work / "repo"
    collab = repo / "jca" / "agent-collab"
    collab.mkdir(parents=True)
    shutil.copyfile(REPLAY_SUPPORT, collab / "replay_support.py")
    shutil.copyfile(REPLAY_CONTROLS, collab / "replay_controls.py")
    driver = collab / "standin_driver.py"
    driver.write_text(BUGGY_BASE_DRIVER, encoding="utf-8")

    git_env = dict(
        os.environ,
        GIT_AUTHOR_NAME="Test",
        GIT_AUTHOR_EMAIL="test@example.com",
        GIT_COMMITTER_NAME="Test",
        GIT_COMMITTER_EMAIL="test@example.com",
    )
    for cmd in (
        ["git", "init", "-q"],
        ["git", "add", "."],
        ["git", "commit", "-q", "-m", "base"],
    ):
        subprocess.run(cmd, cwd=repo, env=git_env, check=True)

    # Fix the driver in the worktree (uncommitted), then run --compare-base HEAD in one command.
    driver.write_text(FIXED_DRIVER, encoding="utf-8")
    log_dir = work / "logs"
    res = subprocess.run(
        [
            sys.executable,
            str(collab / "replay_controls.py"),
            "--compiler", str(compiler),
            "--mode", "reject",
            "--program", "alpha",
            "--option", "-overwrite_ml",
            "--compare-base", "HEAD",
            "--log-dir", str(log_dir),
            "--json",
            "standin_driver.py",
        ],
        cwd=repo,
        text=True,
        capture_output=True,
    )
    assert res.returncode == 0, res.stdout + res.stderr
    base_data, wt_data = json.loads(res.stdout)
    assert base_data["label"].startswith("base:"), base_data["label"]
    assert wt_data["label"] == "worktree", wt_data["label"]

    # Base: appends to alpha.ml after beta compiled, charging a spurious ocaml failure to beta.
    assert len(base_data["ml_writes"]) == 1 and base_data["ml_writes"][0]["mode"] == "a", base_data["ml_writes"]
    base_diff = {p["label"]: p["differences"] for p in base_data["report"]["programs"] if p["status"] == "differs"}
    assert any("beta" in label for label in base_diff), base_diff

    # Worktree: 0 writable .ml opens, only alpha differs.
    assert wt_data["ml_writes"] == [], wt_data["ml_writes"]
    wt_diff = [p["label"] for p in wt_data["report"]["programs"] if p["status"] == "differs"]
    assert len(wt_diff) == 1 and "alpha" in wt_diff[0], wt_diff
    assert (log_dir / "worktree.json").is_file() and (log_dir / "worktree.log").is_file()

    # --base HEAD with stall exposes the missing `else` on base (runs OCaml on stalled outputs: 3 vs 2).
    res_base = subprocess.run(
        [
            sys.executable,
            str(collab / "replay_controls.py"),
            "--compiler", str(compiler),
            "--mode", "stall",
            "--program", "alpha",
            "--option", "-overwrite_ml",
            "--base", "HEAD",
            "--json",
            "standin_driver.py",
        ],
        cwd=repo,
        text=True,
        capture_output=True,
    )
    assert res_base.returncode == 0, res_base.stdout + res_base.stderr
    base_stall = json.loads(res_base.stdout)
    assert len(base_stall["ocaml_runs"]) == 3, base_stall["ocaml_runs"]


def test_replay_all_registration():
    spec = importlib.util.spec_from_file_location("replay_all_check", REPLAY_ALL)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    assert "replay_controls.py" in mod.SELF
    planned_self, skipped_self = mod.plan_python_checks(None, lambda n: n == "replay_controls.py")
    assert planned_self == [] and skipped_self == [], (planned_self, skipped_self)
    planned_test, skipped_test = mod.plan_python_checks(None, lambda n: n == "replay_controls_test.py")
    assert [name for name, _ in planned_test] == ["replay_controls_test.py"] and skipped_test == []


def main():
    assert shutil.which("ocaml"), "ocaml must be on PATH to run replay_controls_test.py"
    with TemporaryDirectory(prefix="replay-controls-test-") as tmp:
        work = Path(tmp)
        compiler = work / "standin_compiler"
        compiler.write_text(STANDIN_COMPILER, encoding="utf-8")
        compiler.chmod(0o755)
        fixed_driver = work / "fixed_driver.py"
        fixed_driver.write_text(FIXED_DRIVER, encoding="utf-8")

        test_modes_and_targeting(work, compiler, fixed_driver)
        test_fail_closed_errors(work, compiler, fixed_driver)
        test_audit_hook(work, compiler)
        test_check_timeout_and_strict(work, compiler, fixed_driver)
        test_git_base_and_compare_base(work, compiler)
        test_replay_all_registration()

    print(
        "Injected-failure controls pass on all six modes, option targeting, "
        "fail-closed misses, .ml write auditing, ocaml counting, and git-archive base comparisons."
    )


if __name__ == "__main__":
    main()
