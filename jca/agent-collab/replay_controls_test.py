"""Self-contained tests for replay_controls.py.

Uses a stand-in Python compiler and stand-in drivers to test every injection mode,
targeting rule, fail-closed error, Python `.ml` write audit hook, `ocaml` shim,
`--expect-differs`, `--check-timeout` forwarding, `--strict`, and `--base`/`--compare-base` via `git archive`.

With no arguments, calls every top-level `test_*` function of this file and requires each to
return None. Given names of such functions, calls only those. This does not detect a decorator
that swallows the call, a test that returns early, or a `test_*` function defined inside another
function or a class.
"""
import argparse
import ast
from contextlib import redirect_stderr
import fcntl
import importlib.util
import inspect
from io import StringIO
import json
import os
from pathlib import Path
import shutil
import signal
import subprocess
import sys
from tempfile import TemporaryDirectory, TemporaryFile
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
REPLAY_CONTROLS = HERE / "replay_controls.py"
REPLAY_SUPPORT = HERE / "replay_support.py"
REPLAY_INSTRUMENTED = HERE / "replay_instrumented.py"
REPLAY_ALL = HERE / "replay-all.py"

if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))
import replay_controls
import replay_test_support
from replay_test_support import (
    is_lock_held as _is_lock_held,
    wait_for_file as _wait_for_file,
    wait_for_lock_release as _wait_for_lock_release,
)

STANDIN_COMPILER = '''#!/usr/bin/env python3
import fcntl
import json
import os
from pathlib import Path
import signal
import sys
import time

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
if text.startswith("LOCK_SLEEP:"):
    parts = text.strip().split(":")
    _, lock_str, ready_str = parts[0], parts[1], parts[2]
    done_str = parts[3] if len(parts) > 3 else None
    lock_fd = os.open(lock_str, os.O_CREAT | os.O_RDWR, 0o644)
    fcntl.flock(lock_fd, fcntl.LOCK_EX)
    ready_path = Path(ready_str)
    tmp_ready = ready_path.with_name(ready_path.name + ".tmp")
    tmp_ready.write_text("ready\\n", encoding="utf-8")
    tmp_ready.replace(ready_path)
    time.sleep(15)
    if done_str:
        Path(done_str).write_text("finished\\n", encoding="utf-8")
    sys.exit(0)
if "SIGNAL_KILL" in text:
    os.kill(os.getpid(), signal.SIGKILL)
if "EXIT_137" in text:
    sys.exit(137)
if "FAIL_COMPILE" in text:
    print("forced compile failure", file=sys.stderr)
    sys.exit(2)


def write_atomic(target, content):
    tmp = target.with_name(target.name + f".tmp.{os.getpid()}")
    tmp.write_text(content, encoding="utf-8")
    tmp.replace(target)


if "-no_sig" not in args:
    write_atomic(gadt.with_suffix(".gadti"), f"val {gadt.stem} : int\\n")
if "-no_ml" not in args:
    ml_target = gadt.with_suffix(".ml")
    i = 0
    while i < len(args):
        if args[i] == "-ml_file" and i + 1 < len(args):
            ml_target = Path(args[i + 1])
            i += 2
            continue
        i += 1
    if "-overwrite_ml" in args or not ml_target.exists():
        write_atomic(ml_target, f"let {gadt.stem} = 1\\n")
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
        # Bug: append creates alpha.ml even when the compiler rejected alpha.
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


# A compile's timeout starts at its launch, so under load it can end the wrapper before the
# stall is recorded. This hook runs in the driver, where replay_controls.py's own
# sitecustomize chains to it, and holds the timeout back until the compile has stalled or
# exited. The drivers compile one program at a time, so a new stall record is the current
# compile's.
STALL_CLOCK_HOOK = '''"""Start a compile's subprocess timeout once the compile has stalled or exited."""
import json
import os
from pathlib import Path
import subprocess
import time

_wrapper = os.environ.get("JCA_CONTROL_COMPILER_WRAPPER")
_communicate = subprocess.Popen.communicate
_seen = 0


def _stalls():
    log = Path(_wrapper).parent.parent / "compiles.jsonl"
    if not log.exists():
        return 0
    lines = log.read_text(encoding="utf-8").splitlines(keepends=True)
    return sum(json.loads(line).get("stalled") is True for line in lines if line.endswith("\\n"))


def communicate(self, input=None, timeout=None):
    global _seen
    if timeout is not None and os.path.realpath(self.args[0]) == _wrapper:
        while self.poll() is None and _stalls() == _seen:
            time.sleep(0.01)
        _seen = _stalls()
    return _communicate(self, input, timeout)


if _wrapper:
    subprocess.Popen.communicate = communicate
'''

# Ends a run whose stall is never recorded or never capped; a passing run does not wait for it.
STALL_HANG_LIMIT_S = 120


def run_cli(args, *, cwd=HERE, env=None, script=None):
    target = REPLAY_CONTROLS if script is None else script
    return replay_test_support.run_python(
        [target, *args],
        cwd=cwd,
        env=env,
        label="replay_controls.py",
    )


def write_stall_clock_hook(work):
    hook_dir = work / "stall_clock"
    hook_dir.mkdir()
    (hook_dir / "sitecustomize.py").write_text(STALL_CLOCK_HOOK, encoding="utf-8")


# Runs every control whose driver compiles under a timeout that a loaded machine can exceed.
# A control of a real timeout, such as LOCK_SLEEP, uses run_cli.
def run_stall_cli(work, args, *, env=None, **kwargs):
    env = dict(os.environ if env is None else env)
    env["PYTHONPATH"] = os.pathsep.join(
        filter(None, [str(work / "stall_clock"), env.get("PYTHONPATH")]))
    return run_cli(["--timeout", STALL_HANG_LIMIT_S, *args], env=env, **kwargs)


def run_control_checked(*args, **kwargs):
    prev = os.environ.get("PYTHONWARNINGS")
    os.environ["PYTHONWARNINGS"] = replay_test_support.resource_warning_env()["PYTHONWARNINGS"]
    try:
        # In-process calls have no outer CLI capture for the supervisor.
        with TemporaryFile(mode="w+", errors="replace") as diagnostics:
            saved_stderr = os.dup(2)
            try:
                os.dup2(diagnostics.fileno(), 2)
                res = replay_controls.run_control(*args, **kwargs)
            finally:
                os.dup2(saved_stderr, 2)
                os.close(saved_stderr)
                diagnostics.seek(0)
                captured = diagnostics.read()
                sys.stderr.write(captured)
                replay_test_support.assert_no_unclosed_file_warning(
                    captured, label="replay_controls supervisor"
                )
    finally:
        if prev is None:
            os.environ.pop("PYTHONWARNINGS", None)
        else:
            os.environ["PYTHONWARNINGS"] = prev
    replay_test_support.assert_no_unclosed_file_warning(
        res.stderr, label="replay_controls.run_control"
    )
    return res


def test_control_diagnostic_on_exception():
    failure = RuntimeError("control failed")

    def fail():
        os.write(2, b"supervisor diagnostic\n")
        raise failure

    forwarded = StringIO()
    with patch.object(replay_controls, "run_control", fail), redirect_stderr(forwarded):
        try:
            run_control_checked()
        except RuntimeError as exc:
            assert exc is failure, exc
        else:
            raise AssertionError("run_control_checked swallowed the exception")
    assert forwarded.getvalue() == "supervisor diagnostic\n", forwarded.getvalue()


def test_modes_and_targeting(work, compiler, fixed_driver):
    # 1. Baseline none mode: 3 compiles, 4 ocaml runs, 0 writable .ml opens.
    res = run_stall_cli(
        work, ["--compiler", str(compiler), "--mode", "none", "--json", str(fixed_driver)])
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
    res = run_stall_cli(work, [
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
    res = run_stall_cli(work, [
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
    # Have the driver observe the files on disk immediately after the failed compile so
    # deleting the move or replacing it with unlink() fails this test.
    export_report = work / "export_observed.json"
    export_driver = work / "export_driver.py"
    export_driver.write_text(f'''"""Stand-in driver that inspects export failure artifacts immediately."""
import replay_support
replay_support.guard(__name__, __file__, revision="abcdef0", compiler="positional")
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

exe = Path(sys.argv[1]).resolve(strict=True)
with TemporaryDirectory() as tmp:
    out = Path(tmp)
    src = out / "alpha.gadt"
    src.write_text("ok", encoding="utf-8")
    res = subprocess.run([exe, "-full_annot", "-overwrite_ml", src],
                         text=True, capture_output=True, timeout=10)
    ml_path = src.with_suffix(".ml")
    failed_path = Path(str(ml_path) + ".failed")
    gadti_path = src.with_suffix(".gadti")
    Path({str(export_report)!r}).write_text(json.dumps({{
        "returncode": res.returncode,
        "ml_exists": ml_path.exists(),
        "failed_exists": failed_path.exists(),
        "failed_text": failed_path.read_text(encoding="utf-8") if failed_path.exists() else None,
        "gadti_exists": gadti_path.exists(),
        "gadti_text": gadti_path.read_text(encoding="utf-8") if gadti_path.exists() else None,
    }}), encoding="utf-8")
    assert res.returncode == 0, res.stderr
''', encoding="utf-8")
    res = run_cli([
        "--compiler", str(compiler),
        "--mode", "export",
        "--program", "alpha",
        "--option", "-overwrite_ml",
        "--json",
        str(export_driver),
    ])
    assert res.returncode == 0, res.stdout + res.stderr
    data = json.loads(res.stdout)
    assert len(data["injected"]) == 1 and data["injected"][0]["injected_ok"] is True, data["injected"]
    assert data["injected"][0]["gadti_existed"] is True and data["injected"][0]["exit_code"] == 1, data["injected"]
    assert data["ocaml_runs"] == [], data["ocaml_runs"]
    assert data["ml_writes"] == [], data["ml_writes"]
    obs = json.loads(export_report.read_text(encoding="utf-8"))
    assert obs["returncode"] == 1, obs
    assert obs["ml_exists"] is False, obs
    assert obs["failed_exists"] is True and obs["failed_text"] == "let alpha = 1\n", obs
    assert obs["gadti_exists"] is True and obs["gadti_text"] == "val alpha : int\n", obs

    # Repeated-path reject records actual stale output existence (not hard-coded False).
    repeated_driver = work / "repeated_driver.py"
    repeated_driver.write_text('''"""Stand-in driver reusing one .gadt path without deleting prior outputs."""
import replay_support
replay_support.guard(__name__, __file__, revision="abcdef0", compiler="positional")
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

exe = Path(sys.argv[1]).resolve(strict=True)
with TemporaryDirectory() as tmp:
    src = Path(tmp) / "shared.gadt"
    for _ in range(2):
        src.write_text("ok", encoding="utf-8")
        res = subprocess.run([exe, "-overwrite_ml", src], text=True, capture_output=True, timeout=10)
        assert res.returncode == 0, res.stderr
''', encoding="utf-8")
    res_occ1 = run_cli([
        "--compiler", str(compiler),
        "--mode", "reject",
        "--program", "shared",
        "--occurrence", "1",
        "--json",
        str(repeated_driver),
    ])
    assert res_occ1.returncode == 0, res_occ1.stdout + res_occ1.stderr
    occ1 = json.loads(res_occ1.stdout)["injected"][0]
    assert occ1["ml_existed"] is False and occ1["gadti_existed"] is False, occ1

    res_occ2 = run_cli([
        "--compiler", str(compiler),
        "--mode", "reject",
        "--program", "shared",
        "--occurrence", "2",
        "--json",
        str(repeated_driver),
    ])
    assert res_occ2.returncode == 0, res_occ2.stdout + res_occ2.stderr
    occ2 = json.loads(res_occ2.stdout)["injected"][0]
    assert occ2["ml_existed"] is True and occ2["gadti_existed"] is True, occ2

    # 5. tamper (default stdin): file ocaml succeeds, stdin ocaml exits 3, charged to alpha.
    res = run_stall_cli(work, [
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
    res = run_stall_cli(work, [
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
    res = run_stall_cli(work, [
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
    res = run_stall_cli(work, [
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


def test_ocaml_attribution(work, compiler):
    def report_rows(programs):
        return [(p["label"].split()[0], p["differences"]) for p in programs]

    driver = work / "attribution_driver.py"
    driver.write_text('''"""Run file and stdin probes against successive exports of the same path."""
import replay_support
replay_support.guard(__name__, __file__, revision="abcdef0", compiler="positional")
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory


def check_ocaml(args, **kwargs):
    return subprocess.run(["ocaml", "-noinit", *args], check=True, capture_output=True,
                          text=True, timeout=15, **kwargs)


with TemporaryDirectory() as tmp:
    work = Path(tmp)
    check_ocaml(["-stdin"], input="let () = ()\\n")
    for name in ("alpha", "alpha", "beta"):
        source = work / f"{name}.gadt"
        source.write_text("ok\\n", encoding="utf-8")
        export = work / f"{name}_export.ml"
        command = [sys.argv[1], "-overwrite_ml", "-ml_file", export, source]
        if name == "beta":
            with subprocess.Popen(command, 0) as proc:
                assert proc.wait(timeout=10) == 0
        else:
            subprocess.run(command, check=True, capture_output=True, timeout=10)
        check_ocaml([export.name], cwd=work)
        check_ocaml(["-I", str(work), "-stdin"], input=export.read_text(encoding="utf-8"))
    check_ocaml(["alpha_export.ml"], cwd=work)
    # Undeclared stdin probe after beta falls back to latest-compile (beta = #3).
    check_ocaml(["-stdin"], input=(work / "alpha_export.ml").read_text(encoding="utf-8"))
    # Declared stdin probe skips the intervening beta compile and matches alpha (#2).
    with replay_support.probe_source(work / "alpha_export.ml"):
        check_ocaml(["-stdin"], input=(work / "alpha_export.ml").read_text(encoding="utf-8"))
    # Declared relative path resolves against cwd and matches alpha (#2).
    with replay_support.probe_source("alpha_export.ml"):
        check_ocaml(["-stdin"], input=(work / "alpha_export.ml").read_text(encoding="utf-8"), cwd=work)
    # Declared path never compiled on this thread stays unattributed instead of falling back.
    with replay_support.probe_source(work / "uncompiled.ml"):
        check_ocaml(["-stdin"], input="let () = ()\\n")
    # Exiting probe_source clears the declaration; undeclared stdin returns to latest-compile (#3).
    check_ocaml(["-stdin"], input=(work / "beta_export.ml").read_text(encoding="utf-8"))

    # Report mode observes subprocess.run compiles only. This one has no export
    # and cannot supersede the second alpha even though it names the same path.
    subprocess.run([sys.argv[1], "-no_ml", "-ml_file", "alpha_export.ml", "beta.gadt"],
                   cwd=work, check=True, capture_output=True, timeout=10)
    with replay_support.probe_source("alpha_export.ml"):
        failed = check_ocaml(["-stdin"], input="let () = exit 21\\n", cwd=work)
    int(failed.stdout)
    (work / "script.ml").write_text("let () = exit 24\\n", encoding="utf-8")
    with replay_support.probe_source(work / "alpha_export.ml"):
        check_ocaml(["script.ml", "-stdin"], cwd=work)
    with replay_support.probe_source("uncompiled.ml"):
        check_ocaml(["-stdin"], input="let () = exit 22\\n", cwd=work)
    check_ocaml(["-stdin"], input="let () = exit 23\\n")
''', encoding="utf-8")
    res = run_cli(["--compiler", str(compiler), "--json", str(driver)])
    assert res.returncode == 0, res.stdout + res.stderr
    data = json.loads(res.stdout)
    runs = data["ocaml_runs"]
    assert [run["returncode"] for run in runs] == [0] * 13 + [21, 24, 22, 23], runs
    assert [(run["stdin"], run["compile_index"]) for run in runs] == [
        (True, None), (False, 1), (True, 1), (False, 2), (True, 2),
        (False, 3), (True, 3), (False, 2), (True, 3),
        (True, 2), (True, 2), (True, None), (True, 3),
        (True, 2), (True, None), (True, None), (True, 4),
    ], runs
    assert [run["attribution"] for run in runs] == (
        [None]
        + ["output-path", "latest-compile"] * 4
        + ["output-path", "output-path", None, "latest-compile"]
        + ["output-path", None, None, "latest-compile"]
    ), runs
    resolved = str(compiler.resolve())
    assert [run["compiler"] for run in runs] == (
        [None] + [resolved] * 8 + [resolved, resolved, None, resolved]
        + [resolved, None, None, resolved]
    ), runs
    report = data["report"]
    assert report_rows(report["programs"]) == [
        ("alpha", []), ("alpha", ["ocaml exited with 21"]),
        ("beta", ["ocaml exited with 23"]),
        ("(unattributed)", ["ocaml exited with 24", "ocaml exited with 22"]),
    ], report
    unfinished = report["programs"][1]["unfinished"]
    assert len(unfinished) == 1 and unfinished[0].endswith(": ValueError"), report
    assert "2 differences under no program" in report["summary"], report

    # Interleave two threads' compiles and verify per-thread output-path and latest-compile chains.
    threaded_driver = work / "threaded_attribution_driver.py"
    threaded_driver.write_text('''"""Interleave compiles and probes across two worker threads."""
import replay_support
replay_support.guard(__name__, __file__, revision="abcdef0", compiler="positional")
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import threading


def compile_one(work, stem):
    source = work / f"{stem}.gadt"
    source.write_text("ok\\n", encoding="utf-8")
    export = work / f"{stem}_export.ml"
    subprocess.run(
        [sys.argv[1], "-overwrite_ml", "-ml_file", export.name.encode(), source],
        cwd=work, check=True, capture_output=True, timeout=10,
    )
    return export


def probe_stdin(tag, text):
    subprocess.run(
        ["ocaml", "-noinit", "-I", tag, "-stdin"],
        input=text, text=True, check=True, capture_output=True, timeout=15,
    )


with TemporaryDirectory() as tmp:
    work = Path(tmp)
    barrier = threading.Barrier(2)
    probe_barrier = threading.Barrier(2)
    probe_done_barrier = threading.Barrier(2)
    step_a1_done = threading.Event()
    step_b1_done = threading.Event()
    step_a2_done = threading.Event()
    exports = {}
    errors = []

    def worker_a():
        try:
            exports["a1"] = compile_one(work, "a1")
            step_a1_done.set()
            assert step_b1_done.wait(timeout=10)
            exports["a2"] = compile_one(work, "a2")
            step_a2_done.set()
            barrier.wait(timeout=10)
            # Keep both threads' probe_source scopes open simultaneously.
            with replay_support.probe_source(exports["a1"]):
                probe_barrier.wait(timeout=10)
                probe_stdin("tag_a_declared_a1", "let () = exit 31\\n")
                probe_done_barrier.wait(timeout=10)
            probe_stdin("tag_a_latest", exports["a2"].read_text(encoding="utf-8"))
            with replay_support.probe_source(exports["b1"]):
                probe_stdin("tag_a_cross_b1", "let () = exit 33\\n")
        except BaseException as exc:
            errors.append(exc)

    def worker_b():
        try:
            assert step_a1_done.wait(timeout=10)
            exports["b1"] = compile_one(work, "b1")
            step_b1_done.set()
            assert step_a2_done.wait(timeout=10)
            exports["b2"] = compile_one(work, "b2")
            barrier.wait(timeout=10)
            with replay_support.probe_source(exports["b1"]):
                probe_barrier.wait(timeout=10)
                probe_stdin("tag_b_declared_b1", "let () = exit 32\\n")
                probe_done_barrier.wait(timeout=10)
            probe_stdin("tag_b_latest", exports["b2"].read_text(encoding="utf-8"))
            with replay_support.probe_source(exports["a1"]):
                probe_stdin("tag_b_cross_a1", "let () = ()\\n")
        except BaseException as exc:
            errors.append(exc)

    ta = threading.Thread(target=worker_a)
    tb = threading.Thread(target=worker_b)
    ta.start()
    tb.start()
    ta.join(timeout=30)
    tb.join(timeout=30)
    assert not errors, errors
''', encoding="utf-8")
    res_t = run_cli(["--compiler", str(compiler), "--json", str(threaded_driver)])
    assert res_t.returncode == 0, res_t.stdout + res_t.stderr
    data_t = json.loads(res_t.stdout)
    compile_by_stem = {
        Path(c["filename"]).stem: c["compile_index"] for c in data_t["compiles"]
    }
    assert set(compile_by_stem) == {"a1", "b1", "a2", "b2"}, compile_by_stem
    # Strict interleaving: a1 < b1 < a2 < b2.
    assert (
        compile_by_stem["a1"]
        < compile_by_stem["b1"]
        < compile_by_stem["a2"]
        < compile_by_stem["b2"]
    ), compile_by_stem
    by_tag = {}
    for run in data_t["ocaml_runs"]:
        argv = run["argv"]
        tag = argv[argv.index("-I") + 1]
        by_tag[tag] = (run["compile_index"], run["attribution"], run["compiler"])
    assert by_tag == {
        "tag_a_declared_a1": (compile_by_stem["a1"], "output-path", resolved),
        "tag_a_latest": (compile_by_stem["a2"], "latest-compile", resolved),
        "tag_a_cross_b1": (None, None, None),
        "tag_b_declared_b1": (compile_by_stem["b1"], "output-path", resolved),
        "tag_b_latest": (compile_by_stem["b2"], "latest-compile", resolved),
        "tag_b_cross_a1": (None, None, None),
    }, by_tag
    report_t = data_t["report"]
    assert report_rows(report_t["programs"]) == [
        ("a1", ["ocaml exited with 31"]), ("b1", ["ocaml exited with 32"]),
        ("a2", []), ("b2", []), ("(unattributed)", ["ocaml exited with 33"]),
    ], report_t

    # End-to-end thesis-review-14.py control against a fake legacy float-mode compiler:
    # midpoint_rejected intervenes between float_crossing and its delayed ocaml -stdin probe.
    legacy_compiler = work / "legacy_float_compiler"
    legacy_compiler.write_text('''#!/usr/bin/env python3
import pathlib, sys
args = sys.argv[1:]
if "-help" in args:
    print("  -num_is <mode> legacy float mode")
    sys.exit(0)
src = pathlib.Path(args[-1])
stem = src.stem
if stem in ("lowered_8", "crossing_10", "crossing_one_cap"):
    print("Answers do not converge")
    sys.exit(2)
if stem in ("weaker_supplier", "cap_moves_too_far", "double_outside", "midpoint_rejected"):
    print("numerical abduction failed")
    sys.exit(2)
src.with_suffix(".gadti").write_text("val climb : ok\\n", encoding="utf-8")
if stem == "float_crossing":
    src.with_suffix(".ml").write_text(
        "type nat = Z | S of nat\\n"
        "let rec to_int = function Z -> 0 | S n -> 1 + to_int n\\n"
        "let climb a _ _ _ n =\\n"
        "  if a = -1.5 && to_int n >= 9 then assert false else ()\\n",
        encoding="utf-8",
    )
else:
    src.with_suffix(".ml").write_text("let () = ()\\n", encoding="utf-8")
''', encoding="utf-8")
    legacy_compiler.chmod(0o755)
    res_14 = run_cli([
        "--compiler", str(legacy_compiler),
        "--revision", "e5cd09c",
        "--json",
        str(HERE / "thesis-review-14.py"),
    ])
    assert res_14.returncode == 0, res_14.stdout + res_14.stderr
    data_14 = json.loads(res_14.stdout)
    by_stem_14 = {Path(c["filename"]).stem: c["compile_index"] for c in data_14["compiles"]}
    assert by_stem_14["float_crossing"] < by_stem_14["midpoint_rejected"], by_stem_14
    stdin_runs = [r for r in data_14["ocaml_runs"] if r["stdin"]]
    assert len(stdin_runs) == 1, stdin_runs
    assert stdin_runs[0]["compile_index"] == by_stem_14["float_crossing"], (stdin_runs[0], by_stem_14)
    assert stdin_runs[0]["attribution"] == "output-path", stdin_runs[0]
    assert stdin_runs[0]["compiler"] == str(legacy_compiler.resolve()), stdin_runs[0]

    tampered = run_cli([
        "--compiler", str(legacy_compiler), "--mode", "tamper", "--program", "float_crossing",
        "--json", str(HERE / "thesis-review-14.py"),
    ])
    assert tampered.returncode == 0, tampered.stdout + tampered.stderr
    report_14 = json.loads(tampered.stdout)["report"]
    differing = (p for p in report_14["programs"] if p["status"] == "differs")
    assert report_rows(differing) == [
        ("float_crossing", ["ocaml exited with 3"]),
    ], report_14


def test_fail_closed_errors(work, compiler, fixed_driver):
    # Missed target (nonexistent program) -> exit 2 with observed compiles named.
    res = run_stall_cli(work, [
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
    res = run_stall_cli(work, [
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
    res = run_stall_cli(work, [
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
    res = run_stall_cli(work, [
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

    # stall hitting a failing compile -> exits 2 immediately without stalling.
    res = run_stall_cli(work, [
        "--compiler", str(compiler),
        "--mode", "stall",
        "--program", "alpha",
        "--option", "-overwrite_ml",
        "--driver-arg", "--fail-alpha",
        "--json",
        str(fixed_driver),
    ])
    assert res.returncode == 2, (res.returncode, res.stdout, res.stderr)
    data = json.loads(res.stdout)
    assert any("before stall could reach post-export state" in e for e in data["errors"]), data["errors"]
    assert data["injected"][0].get("stalled") is not True, data["injected"]

    # stall on a successful -no_ml compile (interface-only) still stalls cleanly.
    res = run_stall_cli(work, [
        "--compiler", str(compiler),
        "--mode", "stall",
        "--program", "alpha",
        "--option", "-no_ml",
        "--json",
        str(fixed_driver),
    ])
    assert res.returncode == 0, res.stdout + res.stderr
    data = json.loads(res.stdout)
    assert data["injected"][0]["injected_ok"] is True and data["injected"][0]["stalled"] is True, data["injected"]


def test_expect_differs(work, compiler):
    """The report must name each injected compile, and only `--expect-differs` asks for it."""
    driver = work / "delayed_probe_driver.py"
    driver.write_text('''"""Probe the first export after a later compile, declaring its source on request."""
import replay_support
replay_support.guard(__name__, __file__, revision="abcdef0", compiler="positional")
from contextlib import nullcontext
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

later, option, probe = sys.argv[2:]
with TemporaryDirectory() as tmp:
    work = Path(tmp)
    for name, flag in (("injection", "-overwrite_ml"), (later, option)):
        source = work / f"{name}.gadt"
        source.write_text("ok", encoding="utf-8")
        subprocess.run([sys.argv[1], flag, source], check=True, capture_output=True, timeout=10)
    export = work / "injection.ml"
    with replay_support.probe_source(export) if probe == "declared" else nullcontext():
        subprocess.run(["ocaml", "-stdin"], input=export.read_text(encoding="utf-8"),
                       text=True, check=True, capture_output=True, timeout=15)
''', encoding="utf-8")

    def tamper(driver_args, *options):
        res = run_cli([
            "--compiler", str(compiler), "--mode", "tamper",
            "--program", "injection", "--option", "-overwrite_ml", *options, "--json",
            *(word for arg in driver_args for word in ("--driver-arg", arg)), str(driver),
        ])
        data = json.loads(res.stdout)
        assert data["injected"] and all(c["injected_ok"] for c in data["injected"]), data
        differing = [p["label"] for p in data["report"]["programs"] if p["status"] == "differs"]
        return res.returncode, differing, data["errors"]

    # The program is called `injection` so that its name also stands in the miss's message:
    # that must not turn exit 1 into the exit 2 of an injection error.
    miss = "--expect-differs: no `differs` row in the report names injection -overwrite_ml"
    named = "injection -overwrite_ml"
    for driver_args, options, differing, errors in (
        (("beta", "-overwrite_ml", "declared"), (), [named], []),
        (("beta", "-overwrite_ml", "undeclared"), (), ["beta -overwrite_ml"], [miss]),
        # The same program under other options is another compile.
        (("injection", "-no_ml", "undeclared"), (), ["injection -no_ml"], [miss]),
        # Two injected compiles share a label, so one row leaves the other unnamed.
        (("injection", "-overwrite_ml", "declared"), ("--occurrence", "all"), [named], [miss]),
    ):
        assert tamper(driver_args, *options) == (0, differing, []), (driver_args, options)
        assert tamper(driver_args, *options, "--expect-differs") == (
            1 if errors else 0, differing, errors
        ), (driver_args, options)

    # A driver that prints no report cannot satisfy the check.
    silent = work / "silent_driver.py"
    silent.write_text(
        "import subprocess, sys\nfrom pathlib import Path\n"
        "if False:\n"
        "    replay_support.guard(__name__, __file__, revision='abcdef0', compiler='positional')\n"
        "source = Path(__file__).with_name('silent_case.gadt')\n"
        "source.write_text('ok', encoding='utf-8')\n"
        "subprocess.run([sys.argv[1], '-overwrite_ml', source], check=True)\n",
        encoding="utf-8",
    )
    silent_args = [
        "--compiler", str(compiler), "--mode", "tamper", "--program", "silent_case", "--json", str(silent),
    ]
    assert run_cli(silent_args).returncode == 0
    res = run_cli(["--expect-differs", *silent_args])
    assert res.returncode == 1, (res.returncode, res.stdout, res.stderr)
    assert json.loads(res.stdout)["errors"] == ["--expect-differs: the driver printed no report"], res.stdout

    # No report or no injected compile can exist here, so the option is refused.
    for refused, named_option in (
        (["--mode", "none"], "--mode none"),
        (["--mode", "tamper", "--program", "injection", "--strict"], "--strict"),
    ):
        res = run_cli(["--compiler", str(compiler), *refused, "--expect-differs", str(driver)])
        assert res.returncode == 2 and f"cannot be used with {named_option}" in res.stderr, res.stderr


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
    res = run_stall_cli(work, [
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
    res = run_stall_cli(work, [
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
    examples = repo / "examples"
    collab.mkdir(parents=True)
    examples.mkdir(parents=True)
    shutil.copyfile(REPLAY_SUPPORT, collab / "replay_support.py")
    shutil.copyfile(REPLAY_CONTROLS, collab / "replay_controls.py")
    shutil.copyfile(REPLAY_INSTRUMENTED, collab / "replay_instrumented.py")
    driver = collab / "standin_driver.py"
    driver.write_text(BUGGY_BASE_DRIVER, encoding="utf-8")

    # Track a fixture outside jca/agent-collab (like examples/*.gadt read by thesis-review-45.py)
    # and a driver that reads it via HERE.parents[1] / "examples".
    (examples / "external_fixture.gadt").write_text("from_base\n", encoding="utf-8")
    ext_driver = collab / "external_fixture_driver.py"
    ext_driver.write_text('''"""Stand-in driver reading a tracked fixture under examples/."""
import replay_support
replay_support.guard(__name__, __file__, revision="abcdef0", compiler="positional")
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
exe = Path(sys.argv[1]).resolve(strict=True)
fixture = (HERE.parents[1] / "examples" / "external_fixture.gadt").read_text(encoding="utf-8").strip()
with TemporaryDirectory() as tmp:
    src = Path(tmp) / "moving.gadt"
    src.write_text(fixture + "\\n", encoding="utf-8")
    res = subprocess.run([exe, "-overwrite_ml", src], text=True, capture_output=True, timeout=10)
    assert res.returncode == 0, res.stderr
print("fixture=" + fixture)
''', encoding="utf-8")

    git_env = dict(
        os.environ,
        GIT_AUTHOR_NAME="Test",
        GIT_AUTHOR_EMAIL="test@example.com",
        GIT_COMMITTER_NAME="Test",
        GIT_COMMITTER_EMAIL="test@example.com",
        GIT_CONFIG_GLOBAL="/dev/null",
        GIT_CONFIG_SYSTEM="/dev/null",
    )
    for cmd in (
        ["git", "init", "-q"],
        ["git", "add", "."],
        ["git", "-c", "commit.gpgsign=false", "commit", "-q", "-m", "base"],
    ):
        subprocess.run(cmd, cwd=repo, env=git_env, check=True)

    # Modify the tracked fixture outside jca/agent-collab in the worktree and verify
    # --compare-base HEAD reads each revision's own examples/external_fixture.gadt.
    (examples / "external_fixture.gadt").write_text("from_worktree\n", encoding="utf-8")
    res_ext = run_cli(
        [
            "--compiler", str(compiler),
            "--mode", "reject",
            "--program", "moving",
            "--compare-base", "HEAD",
            "--show-output",
            "--json",
            "jca/agent-collab/external_fixture_driver.py",
        ],
        cwd=repo,
        script=collab / "replay_controls.py",
    )
    assert res_ext.returncode == 0, res_ext.stdout + res_ext.stderr
    ext_base, ext_wt = json.loads(res_ext.stdout)
    assert "fixture=from_base" in ext_base["stdout"], ext_base["stdout"]
    assert "fixture=from_worktree" in ext_wt["stdout"], ext_wt["stdout"]

    # Fix the driver in the worktree (uncommitted), then run --compare-base HEAD in one command,
    # passing a repository-relative driver path from repo root.
    driver.write_text(FIXED_DRIVER, encoding="utf-8")
    log_dir = work / "logs"
    compiler_alias = work / "compiler_alias"
    compiler_alias.symlink_to(compiler)
    res = run_stall_cli(
        work,
        [
            "--compiler", str(compiler_alias),
            "--mode", "reject",
            "--program", "alpha",
            "--option", "-overwrite_ml",
            "--compare-base", "HEAD",
            "--log-dir", str(log_dir),
            "--json",
            "jca/agent-collab/standin_driver.py",
        ],
        cwd=repo,
        script=collab / "replay_controls.py",
    )
    assert res.returncode == 0, res.stdout + res.stderr
    base_data, wt_data = json.loads(res.stdout)
    assert base_data["label"].startswith("base:"), base_data["label"]
    assert wt_data["label"] == "worktree", wt_data["label"]
    for data, indexes in ((base_data, [3, 2]), (wt_data, [3, 3])):
        assert data["compiler"] == str(compiler.resolve()), data
        assert [(run["compile_index"], run["compiler"]) for run in data["ocaml_runs"]] == [
            (index, data["compiler"]) for index in indexes
        ], data["ocaml_runs"]

    # The buggy driver still appends to alpha.ml after compiling beta.
    writes = base_data["ml_writes"]
    assert [(w["filename"], w["mode"]) for w in writes] == [("alpha.ml", "a")], writes

    # Alpha's rejection alone would already mark compile 2 as different.
    delayed = base_data["ocaml_runs"][-1]
    assert delayed["returncode"] != 0 and delayed["attribution"] == "output-path", delayed
    programs = base_data["report"]["programs"]
    assert [(p["label"].split()[0], p["status"]) for p in programs] == [
        ("alpha", "same"), ("alpha", "differs"), ("beta", "same"),
    ], programs
    assert f"ocaml exited with {delayed['returncode']}" in programs[1]["differences"], programs

    # Worktree: 0 writable .ml opens, only alpha differs.
    assert wt_data["ml_writes"] == [], wt_data["ml_writes"]
    wt_diff = [p["label"] for p in wt_data["report"]["programs"] if p["status"] == "differs"]
    assert len(wt_diff) == 1 and "alpha" in wt_diff[0], wt_diff
    assert (log_dir / "worktree.json").is_file() and (log_dir / "worktree.log").is_file()

    # --base HEAD with stall exposes the missing `else` on base (runs OCaml on stalled outputs: 3 vs 2).
    res_base = run_stall_cli(
        work,
        [
            "--compiler", str(compiler),
            "--mode", "stall",
            "--program", "alpha",
            "--option", "-overwrite_ml",
            "--base", "HEAD",
            "--json",
            "standin_driver.py",
        ],
        cwd=repo,
        script=collab / "replay_controls.py",
    )
    assert res_base.returncode == 0, res_base.stdout + res_base.stderr
    base_stall = json.loads(res_base.stdout)
    assert len(base_stall["ocaml_runs"]) == 3, base_stall["ocaml_runs"]


def test_ml_file_stale_export_and_timeout_cleanup(work, compiler):
    # 1. -ml_file destination is honored by drop, export (checking alternate.ml.failed), and tamper.
    ml_file_report = work / "ml_file_export.json"
    ml_file_driver = work / "ml_file_driver.py"
    ml_file_driver.write_text(f'''"""Stand-in driver using -ml_file."""
import replay_support
replay_support.guard(__name__, __file__, revision="abcdef0", compiler="positional")
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

exe = Path(sys.argv[1]).resolve(strict=True)
with TemporaryDirectory() as tmp:
    out = Path(tmp)
    src = out / "control.gadt"
    alt = out / "alternate.ml"
    src.write_text("ok", encoding="utf-8")
    res = subprocess.run([exe, "-overwrite_ml", "-ml_file", str(alt), src],
                         text=True, capture_output=True, timeout=10)
    failed = Path(str(alt) + ".failed")
    Path({str(ml_file_report)!r}).write_text(json.dumps({{
        "returncode": res.returncode,
        "alt_exists": alt.exists(),
        "failed_exists": failed.exists(),
        "failed_text": failed.read_text(encoding="utf-8") if failed.exists() else None,
        "gadti_exists": src.with_suffix(".gadti").exists(),
    }}), encoding="utf-8")
    assert res.returncode == 0, res.stderr
    assert alt.exists(), "alternate.ml missing"
    if alt.exists():
        subprocess.run(["ocaml", "-stdin"], input=alt.read_text(encoding="utf-8"),
                       text=True, capture_output=True, check=True, timeout=15)
''', encoding="utf-8")

    res_drop = run_cli([
        "--compiler", str(compiler),
        "--mode", "drop",
        "--program", "control",
        "--json",
        str(ml_file_driver),
    ])
    assert res_drop.returncode == 0, res_drop.stdout + res_drop.stderr
    data_drop = json.loads(res_drop.stdout)
    assert data_drop["injected"][0]["injected_ok"] is True, data_drop["injected"]
    assert data_drop["injected"][0]["ml_path"].endswith("alternate.ml"), data_drop["injected"]
    assert any("alternate.ml missing" in d for d in data_drop["report"]["programs"][0]["differences"]), data_drop["report"]

    res_export = run_cli([
        "--compiler", str(compiler),
        "--mode", "export",
        "--program", "control",
        "--json",
        str(ml_file_driver),
    ])
    assert res_export.returncode == 0, res_export.stdout + res_export.stderr
    obs_alt = json.loads(ml_file_report.read_text(encoding="utf-8"))
    assert obs_alt["returncode"] == 1 and obs_alt["alt_exists"] is False, obs_alt
    assert obs_alt["failed_exists"] is True and obs_alt["failed_text"] == "let control = 1\n", obs_alt
    assert obs_alt["gadti_exists"] is True, obs_alt

    res_tamper = run_cli([
        "--compiler", str(compiler),
        "--mode", "tamper",
        "--program", "control",
        "--json",
        str(ml_file_driver),
    ])
    assert res_tamper.returncode == 0, res_tamper.stdout + res_tamper.stderr
    data_tamper = json.loads(res_tamper.stdout)
    assert data_tamper["ocaml_runs"][0]["returncode"] == 3, data_tamper["ocaml_runs"]

    # 2. Pre-existing .ml without -overwrite_ml fails closed and leaves the file untouched.
    stale_driver = work / "stale_driver.py"
    sentinel_file = work / "sentinel.ml"
    sentinel_file.write_text("(* user ml *)\n", encoding="utf-8")
    stale_driver.write_text(f'''"""Stand-in driver omitting -overwrite_ml with pre-existing .ml."""
import replay_support
replay_support.guard(__name__, __file__, revision="abcdef0", compiler="positional")
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

exe = Path(sys.argv[1]).resolve(strict=True)
with TemporaryDirectory() as tmp:
    src = Path(tmp) / "keep.gadt"
    src.write_text("ok", encoding="utf-8")
    subprocess.run([exe, "-ml_file", {str(sentinel_file)!r}, src],
                   text=True, capture_output=True, check=True, timeout=10)
''', encoding="utf-8")

    res_stale = run_cli([
        "--compiler", str(compiler),
        "--mode", "drop",
        "--program", "keep",
        "--json",
        str(stale_driver),
    ])
    assert res_stale.returncode == 2, (res_stale.returncode, res_stale.stdout, res_stale.stderr)
    data_stale = json.loads(res_stale.stdout)
    assert any("-overwrite_ml was omitted" in e for e in data_stale["errors"]), data_stale["errors"]
    assert sentinel_file.read_text(encoding="utf-8") == "(* user ml *)\n"

    # 3a. Wrapper timeout boundary (compiler): verify the timeout path actually fired
    # (not an ordinary exit) before checking synchronized flock release.
    comp_lock = work / "comp.lock"
    comp_ready = work / "comp.ready"
    comp_finished = work / "comp.finished"
    slow_driver = work / "slow_driver.py"
    slow_driver.write_text(f'''"""Stand-in driver whose compiler run exceeds its timeout."""
import replay_support
replay_support.guard(__name__, __file__, revision="abcdef0", compiler="positional")
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

exe = Path(sys.argv[1]).resolve(strict=True)
with TemporaryDirectory() as tmp:
    src = Path(tmp) / "slow.gadt"
    src.write_text("LOCK_SLEEP:{str(comp_lock)}:{str(comp_ready)}:{str(comp_finished)}\\n", encoding="utf-8")
    subprocess.run([exe, src], text=True, capture_output=True, timeout=1.5)
''', encoding="utf-8")

    res_slow = run_cli([
        "--compiler", str(compiler),
        "--mode", "none",
        "--json",
        str(slow_driver),
    ])
    assert res_slow.returncode == 0, res_slow.stdout + res_slow.stderr
    data_slow = json.loads(res_slow.stdout)
    assert comp_ready.is_file(), "synchronized compiler child never reached its lock"
    assert not comp_finished.exists(), "compiler child exited normally instead of timing out"
    assert data_slow["compiles"][0].get("exit_code") is None, data_slow["compiles"]
    assert any(
        "no answer within 1.5 s" in d for d in data_slow["report"]["programs"][0]["differences"]
    ), data_slow["report"]
    _wait_for_lock_release(comp_lock)

    # 3b. Wrapper timeout boundary (ocaml shim): verify the timeout path actually fired
    # before checking synchronized flock release.
    ocaml_lock = work / "ocaml.lock"
    ocaml_ready = work / "ocaml.ready"
    ocaml_finished = work / "ocaml.finished"
    slow_ocaml_dir = work / "slow_ocaml_bin"
    slow_ocaml_dir.mkdir()
    slow_ocaml = slow_ocaml_dir / "ocaml"
    slow_ocaml.write_text(f'''#!{sys.executable}
import fcntl, os, time
from pathlib import Path
fd = os.open({str(ocaml_lock)!r}, os.O_CREAT | os.O_RDWR, 0o644)
fcntl.flock(fd, fcntl.LOCK_EX)
ready = Path({str(ocaml_ready)!r})
tmp = ready.with_name(ready.name + ".tmp")
tmp.write_text("ready\\n", encoding="utf-8")
tmp.replace(ready)
time.sleep(15)
Path({str(ocaml_finished)!r}).write_text("finished\\n", encoding="utf-8")
''', encoding="utf-8")
    slow_ocaml.chmod(0o755)
    slow_ocaml_driver = work / "slow_ocaml_driver.py"
    slow_ocaml_driver.write_text('''"""Stand-in driver whose ocaml run exceeds its timeout."""
import replay_support
replay_support.guard(__name__, __file__, revision="abcdef0", compiler="positional")
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

exe = Path(sys.argv[1]).resolve(strict=True)
with TemporaryDirectory() as tmp:
    src = Path(tmp) / "ok.gadt"
    src.write_text("ok", encoding="utf-8")
    subprocess.run([exe, "-overwrite_ml", src], text=True, capture_output=True, check=True, timeout=10)
    subprocess.run(["ocaml", str(src.with_suffix(".ml"))], text=True, capture_output=True, timeout=1.5)
''', encoding="utf-8")
    slow_ocaml_env = dict(os.environ, PATH=f"{slow_ocaml_dir}{os.pathsep}{os.environ.get('PATH', '')}")
    res_ocaml = run_cli(
        ["--compiler", str(compiler), "--mode", "none", "--json", str(slow_ocaml_driver)],
        env=slow_ocaml_env,
    )
    assert res_ocaml.returncode == 0, res_ocaml.stdout + res_ocaml.stderr
    data_ocaml = json.loads(res_ocaml.stdout)
    assert ocaml_ready.is_file(), "synchronized ocaml child never reached its lock"
    assert not ocaml_finished.exists(), "ocaml child exited normally instead of timing out"
    assert data_ocaml["ocaml_runs"][0]["returncode"] is None, data_ocaml["ocaml_runs"]
    assert any(
        "TimeoutExpired" in d for d in data_ocaml["report"]["programs"][0]["differences"]
    ), data_ocaml["report"]
    _wait_for_lock_release(ocaml_lock)

    # 3c. Outer harness timeout boundary (replay-all.py killing replay_controls.py's process group):
    # launch the probe harness under _popen_supervised too so a timeout of this test itself
    # cannot orphan the probe harness or its lock-holding children.
    outer_drv_lock = work / "outer_drv.lock"
    outer_cmp_lock = work / "outer_cmp.lock"
    outer_ready = work / "outer.ready"
    outer_driver = work / "outer_driver.py"
    outer_driver.write_text(f'''"""Stand-in driver holding a lock while a compiler child also holds a lock."""
import replay_support
replay_support.guard(__name__, __file__, revision="abcdef0", compiler="positional")
import fcntl
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

exe = Path(sys.argv[1]).resolve(strict=True)
drv_fd = os.open({str(outer_drv_lock)!r}, os.O_CREAT | os.O_RDWR, 0o644)
fcntl.flock(drv_fd, fcntl.LOCK_EX)
with TemporaryDirectory() as tmp:
    src = Path(tmp) / "outer.gadt"
    src.write_text("LOCK_SLEEP:{str(outer_cmp_lock)}:{str(outer_ready)}\\n", encoding="utf-8")
    subprocess.run([exe, src], text=True, capture_output=True, timeout=30)
''', encoding="utf-8")

    harness, harness_life_w, harness_status_path = replay_controls._popen_supervised(
        replay_test_support.python_command(
            [REPLAY_CONTROLS, "--compiler", compiler, "--mode", "none", outer_driver]
        ),
        cwd=HERE,
        env=replay_test_support.resource_warning_env(),
        text=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        status_dir=work,
    )
    try:
        _wait_for_file(outer_ready, timeout=10.0)
        assert _is_lock_held(outer_drv_lock), "driver lock was not held before kill"
        assert _is_lock_held(outer_cmp_lock), "compiler lock was not held before kill"
        os.close(harness_life_w)
        harness_life_w = None
        os.killpg(harness.pid, signal.SIGKILL)
        replay_test_support.finish_popen(
            harness, timeout=5.0, label="replay_controls.py"
        )
    finally:
        if harness_life_w is not None:
            os.close(harness_life_w)
        replay_controls._unlink_quiet(harness_status_path)
        replay_test_support.cleanup_popen(harness, kill_group=True, timeout=5.0)
    _wait_for_lock_release(outer_drv_lock)
    _wait_for_lock_release(outer_cmp_lock)

    # 4. Relative PATH entry for ocaml is resolved before cwd changes to the driver directory.
    rel_bin_root = work / "relpath_cwd"
    rel_bin = rel_bin_root / "relbin"
    rel_bin.mkdir(parents=True)
    real_ocaml = Path(shutil.which("ocaml")).resolve()
    (rel_bin / "ocaml").symlink_to(real_ocaml)
    rel_env = dict(os.environ, PATH=f"relbin{os.pathsep}{os.environ.get('PATH', '')}")
    res_rel = run_stall_cli(
        work,
        ["--compiler", str(compiler), "--mode", "none", "--json", str(work / "fixed_driver.py")],
        cwd=rel_bin_root,
        env=rel_env,
    )
    assert res_rel.returncode == 0, res_rel.stdout + res_rel.stderr
    data_rel = json.loads(res_rel.stdout)
    assert len(data_rel["ocaml_runs"]) == 4 and all(r["returncode"] == 0 for r in data_rel["ocaml_runs"])


# Exercises the lifetime pipe above select()'s descriptor limit.
def test_high_fd_supervisor(work):
    import resource

    limit = resource.getrlimit(resource.RLIMIT_NOFILE)
    soft, hard = limit
    if hard != resource.RLIM_INFINITY and hard <= 1100:
        print(f"Skipped high-descriptor supervisor control (hard RLIMIT_NOFILE {hard})")
        return
    raise_limit = soft != resource.RLIM_INFINITY and soft <= 1100
    if raise_limit:
        target = 2048 if hard == resource.RLIM_INFINITY else min(hard, 2048)
        resource.setrlimit(resource.RLIMIT_NOFILE, (target, hard))
    try:
        for leak in (False, True):
            code = "import sys; sys.exit(42)"
            if leak:
                code = "import os; leaked = open(os.devnull); del leaked; " + code
            status_path = work / "high_fd_status.json"
            status_path.write_bytes(b"")
            life_r, life_w = os.pipe()
            high_life_r = proc = None
            try:
                high_life_r = fcntl.fcntl(life_r, fcntl.F_DUPFD, 1050)
                proc = replay_test_support.popen_python(
                    [
                        REPLAY_CONTROLS,
                        "--_supervise", high_life_r, status_path, "-", "--",
                        *replay_test_support.python_command(["-c", code]),
                    ],
                    start_new_session=True,
                    pass_fds=(high_life_r,),
                )
                try:
                    replay_test_support.finish_popen(
                        proc, timeout=10, label="replay_controls.py --_supervise"
                    )
                except AssertionError as exc:
                    assert leak and replay_test_support.UNCLOSED_FILE_PREFIX in str(exc), exc
                else:
                    assert not leak, "high-descriptor supervisor did not detect the injected leak"
                proc_rc = proc.returncode
                raw = replay_controls._read_status_file(status_path)
                rc, err = replay_controls._decode_supervisor_status(raw, proc_rc)
                assert rc == 42 and err is None, (rc, err, proc_rc)
            finally:
                try:
                    replay_test_support.cleanup_popen(proc, kill_group=True, timeout=5.0)
                finally:
                    os.close(life_r)
                    os.close(life_w)
                    if high_life_r is not None:
                        os.close(high_life_r)
                    replay_controls._unlink_quiet(status_path)
    finally:
        if raise_limit:
            resource.setrlimit(resource.RLIMIT_NOFILE, limit)
    print("High-descriptor supervisor control detected the injected leak.")


def test_signed_status_and_launch_errors(work, compiler):
    # 1. Distinguish compiler signal death (-9) from ordinary exit(137), in both JSON and driver.
    obs_path = work / "status_observed.json"
    status_driver = work / "status_driver.py"
    status_driver.write_text(f'''"""Stand-in driver observing exact compiler and ocaml returncodes."""
import replay_support
replay_support.guard(__name__, __file__, revision="abcdef0", compiler="positional")
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

exe = Path(sys.argv[1]).resolve(strict=True)
with TemporaryDirectory() as tmp:
    out = Path(tmp)
    p_sig = out / "killed.gadt"
    p_sig.write_text("SIGNAL_KILL\\n", encoding="utf-8")
    r_sig = subprocess.run([exe, p_sig], text=True, capture_output=True, timeout=10)
    p_137 = out / "exited137.gadt"
    p_137.write_text("EXIT_137\\n", encoding="utf-8")
    r_137 = subprocess.run([exe, p_137], text=True, capture_output=True, timeout=10)
    o_sig = subprocess.run(["ocaml", "SIGNAL_KILL"], text=True, capture_output=True, timeout=10)
    o_137 = subprocess.run(["ocaml", "EXIT_137"], text=True, capture_output=True, timeout=10)
    Path({str(obs_path)!r}).write_text(json.dumps({{
        "comp_sig": r_sig.returncode,
        "comp_137": r_137.returncode,
        "ocaml_sig": o_sig.returncode,
        "ocaml_137": o_137.returncode,
    }}), encoding="utf-8")
''', encoding="utf-8")

    fake_ocaml_dir = work / "status_ocaml_bin"
    fake_ocaml_dir.mkdir()
    fake_ocaml = fake_ocaml_dir / "ocaml"
    fake_ocaml.write_text(f'''#!{sys.executable}
import os, signal, sys
if "SIGNAL_KILL" in sys.argv[1:]:
    os.kill(os.getpid(), signal.SIGKILL)
if "EXIT_137" in sys.argv[1:]:
    sys.exit(137)
sys.exit(0)
''', encoding="utf-8")
    fake_ocaml.chmod(0o755)
    status_env = dict(os.environ, PATH=f"{fake_ocaml_dir}{os.pathsep}{os.environ.get('PATH', '')}")

    res_status = run_cli(
        ["--compiler", str(compiler), "--mode", "none", "--json", str(status_driver)],
        env=status_env,
    )
    assert res_status.returncode == 0, res_status.stdout + res_status.stderr
    data_status = json.loads(res_status.stdout)
    assert data_status["compiles"][0]["compiler_returncode"] == -9, data_status["compiles"][0]
    assert data_status["compiles"][0]["exit_code"] == -9, data_status["compiles"][0]
    assert data_status["compiles"][1]["compiler_returncode"] == 137, data_status["compiles"][1]
    assert data_status["compiles"][1]["exit_code"] == 137, data_status["compiles"][1]
    assert data_status["ocaml_runs"][0]["returncode"] == -9, data_status["ocaml_runs"][0]
    assert data_status["ocaml_runs"][1]["returncode"] == 137, data_status["ocaml_runs"][1]
    obs = json.loads(obs_path.read_text(encoding="utf-8"))
    assert obs == {"comp_sig": -9, "comp_137": 137, "ocaml_sig": -9, "ocaml_137": 137}, obs

    # 2. Distinguish driver signal death (-9) from driver ordinary exit(137).
    drv_self = work / "drv_self.py"
    drv_self.write_text('''"""Stand-in driver exiting with signal or 137."""
import replay_support
replay_support.guard(__name__, __file__, revision="abcdef0", compiler="positional")
import os, signal, sys
if "--check-sigchld-dfl" in sys.argv:
    assert signal.getsignal(signal.SIGCHLD) == signal.SIG_DFL, signal.getsignal(signal.SIGCHLD)
    print("driver diagnostic", file=sys.stderr)
if "--sigkill" in sys.argv:
    os.kill(os.getpid(), signal.SIGKILL)
sys.exit(137)
''', encoding="utf-8")
    res_drv_sig = run_cli([
        "--compiler", str(compiler), "--mode", "none", "--strict",
        "--driver-arg", "--sigkill", "--json", str(drv_self),
    ])
    assert res_drv_sig.returncode == 0, res_drv_sig.stdout + res_drv_sig.stderr
    assert json.loads(res_drv_sig.stdout)["returncode"] == -9, res_drv_sig.stdout

    res_drv_137 = run_cli([
        "--compiler", str(compiler), "--mode", "none", "--strict", "--json", str(drv_self),
    ])
    assert res_drv_137.returncode == 0, res_drv_137.stdout + res_drv_137.stderr
    assert json.loads(res_drv_137.stdout)["returncode"] == 137, res_drv_137.stdout

    # 3. Launch failure (ENOEXEC truncated ELF binary): distinct from exit 1, fails harness.
    bad_elf = work / "bad_elf_compiler"
    bad_elf.write_bytes(b"\x7fELF\x00\x00\x00\x00")
    bad_elf.chmod(0o755)
    launch_driver = work / "launch_driver.py"
    launch_driver.write_text('''"""Stand-in driver invoking compiler directly on a .gadt file."""
import replay_support
replay_support.guard(__name__, __file__, revision="abcdef0", compiler="positional")
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

exe = Path(sys.argv[1]).resolve(strict=True)
with TemporaryDirectory() as tmp:
    src = Path(tmp) / "probe.gadt"
    src.write_text("ok", encoding="utf-8")
    subprocess.run([exe, src], text=True, capture_output=True, timeout=10)
''', encoding="utf-8")

    res_bad_comp = run_cli(["--compiler", str(bad_elf), "--mode", "none", "--json", str(launch_driver)])
    assert res_bad_comp.returncode == 1, (res_bad_comp.returncode, res_bad_comp.stdout, res_bad_comp.stderr)
    data_bad_comp = json.loads(res_bad_comp.stdout)
    comp0 = data_bad_comp["compiles"][0]
    assert comp0["compiler_returncode"] is None and comp0["exit_code"] is None, comp0
    assert comp0.get("launch_error"), comp0
    assert any("failed to launch compiler" in e for e in data_bad_comp["errors"]), data_bad_comp["errors"]

    # A launch error exits 1 even when it quotes a path that contains `injection `.
    marked_elf = work / "injection compiler"
    shutil.copy2(bad_elf, marked_elf)
    marked_driver = work / "marked_launch_driver.py"
    marked_driver.write_text(
        launch_driver.read_text(encoding="utf-8").replace("probe.gadt", "injection case.gadt"),
        encoding="utf-8",
    )
    for bad_compiler, driver in ((marked_elf, launch_driver), (bad_elf, marked_driver)):
        res = run_cli(["--compiler", str(bad_compiler), "--mode", "none", "--json", str(driver)])
        assert res.returncode == 1, (bad_compiler, driver, res.returncode, res.stdout, res.stderr)
        assert any("injection " in e for e in json.loads(res.stdout)["errors"]), res.stdout

    # Launch failure on ocaml shim (truncated ELF ocaml binary).
    bad_ocaml_dir = work / "bad_ocaml_bin"
    bad_ocaml_dir.mkdir()
    bad_ocaml = bad_ocaml_dir / "ocaml"
    bad_ocaml.write_bytes(b"\x7fELF\x00\x00\x00\x00")
    bad_ocaml.chmod(0o755)
    bad_ocaml_driver = work / "bad_ocaml_driver.py"
    bad_ocaml_driver.write_text('''"""Stand-in driver compiling ok then running ocaml."""
import replay_support
replay_support.guard(__name__, __file__, revision="abcdef0", compiler="positional")
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

exe = Path(sys.argv[1]).resolve(strict=True)
with TemporaryDirectory() as tmp:
    src = Path(tmp) / "probe.gadt"
    src.write_text("ok", encoding="utf-8")
    subprocess.run([exe, "-overwrite_ml", src], text=True, capture_output=True, check=True, timeout=10)
    subprocess.run(["ocaml", str(src.with_suffix(".ml"))], text=True, capture_output=True, timeout=10)
''', encoding="utf-8")
    bad_ocaml_env = dict(os.environ, PATH=f"{bad_ocaml_dir}{os.pathsep}{os.environ.get('PATH', '')}")
    res_bad_ocaml = run_cli(
        ["--compiler", str(compiler), "--mode", "none", "--json", str(bad_ocaml_driver)],
        env=bad_ocaml_env,
    )
    assert res_bad_ocaml.returncode == 1, (res_bad_ocaml.returncode, res_bad_ocaml.stdout, res_bad_ocaml.stderr)
    data_bad_ocaml = json.loads(res_bad_ocaml.stdout)
    oc0 = data_bad_ocaml["ocaml_runs"][0]
    assert oc0["returncode"] is None and oc0.get("launch_error"), oc0
    assert any("failed to launch ocaml" in e for e in data_bad_ocaml["errors"]), data_bad_ocaml["errors"]

    # 4. Missing supervisor status is a supervision error (returncode=None), never child exit 1,
    # even under --strict --mode none.
    rc_empty, err_empty = replay_controls._decode_supervisor_status(b"", 1)
    assert rc_empty is None and "without reporting child status" in err_empty, (rc_empty, err_empty)

    def _silent_exit_supervisor(
        cmd, *, cwd=None, env=None, text=False, stdout=None, stderr=None, status_dir=None
    ):
        life_r, life_w = os.pipe()
        os.close(life_r)
        status_path = work / "silent_status.json"
        status_path.write_bytes(b"")
        proc = subprocess.Popen(
            replay_test_support.python_command(["-c", "import sys; sys.exit(1)"]),
            cwd=cwd, env=replay_test_support.resource_warning_env(env),
            text=text, stdout=stdout, stderr=stderr, start_new_session=True,
        )
        return proc, life_w, status_path

    orig_popen_sup = replay_controls._popen_supervised
    try:
        replay_controls._popen_supervised = _silent_exit_supervisor
        res_missing = run_control_checked(
            launch_driver, compiler, mode="none", strict=True, timeout=5,
        )
    finally:
        replay_controls._popen_supervised = orig_popen_sup
    assert res_missing.returncode is None, res_missing
    assert any("without reporting child status" in e.message for e in res_missing.errors), res_missing.errors

    # 5. Large status payload (128 KiB, generated inside the child to stay well under Linux's
    # per-argv MAX_ARG_STRLEN limit) succeeds without pipe-buffer deadlock across both readers.
    big_msg = "Exec format error: " + ("x" * (128 * 1024))

    big_stderr_path = work / "big_status.stderr"

    def _big_status_supervisor(
        cmd, *, cwd=None, env=None, text=False, stdout=None, stderr=None, status_dir=None
    ):
        life_r, life_w = os.pipe()
        os.close(life_r)
        status_path = work / "big_status.json"
        status_path.write_bytes(b"")
        writer_code = (
            "import json, sys; from pathlib import Path; "
            "msg = 'Exec format error: ' + ('x' * (128 * 1024)); "
            "Path(sys.argv[1]).write_text(json.dumps({'kind': 'launch_error', 'message': msg}), encoding='utf-8'); "
            "sys.exit(126)"
        )
        if stderr is None:
            with open(big_stderr_path, "w", encoding="utf-8") as stderr_file:
                proc = subprocess.Popen(
                    replay_test_support.python_command(["-c", writer_code, status_path]),
                    cwd=cwd, env=replay_test_support.resource_warning_env(env),
                    text=text, stdout=stdout, stderr=stderr_file, start_new_session=True,
                )
        else:
            proc = subprocess.Popen(
                replay_test_support.python_command(["-c", writer_code, status_path]),
                cwd=cwd, env=replay_test_support.resource_warning_env(env),
                text=text, stdout=stdout, stderr=stderr, start_new_session=True,
            )
        return proc, life_w, status_path

    try:
        replay_controls._popen_supervised = _big_status_supervisor
        rc_big, err_big = replay_controls._run_child_tied_to_parent(["ignored"])
        replay_test_support.assert_no_unclosed_file_warning(
            big_stderr_path.read_text(encoding="utf-8"),
            label="replay_controls._run_child_tied_to_parent",
        )
        assert rc_big is None and err_big == big_msg, (rc_big, len(err_big or ""))
        res_big = run_control_checked(
            launch_driver, compiler, mode="none", strict=True, timeout=5,
        )
    finally:
        replay_controls._popen_supervised = orig_popen_sup
    assert res_big.timed_out is False and res_big.returncode is None, res_big
    assert any(big_msg in e.message for e in res_big.errors), res_big.errors

    # 6. Refused thread creation cannot break supervision or orphan a lock-holding child,
    # and any post-Popen exception in run_control or _run_supervisor cleans up its group.
    import threading as _threading
    nothread_lock = work / "nothread.lock"
    nothread_ready = work / "nothread.ready"
    nothread_driver = work / "nothread_driver.py"
    nothread_driver.write_text(f'''"""Stand-in driver holding a lock during timeout under refused Thread.start."""
import replay_support
replay_support.guard(__name__, __file__, revision="abcdef0", compiler="positional")
import fcntl
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

exe = Path(sys.argv[1]).resolve(strict=True)
drv_fd = os.open({str(nothread_lock)!r}, os.O_CREAT | os.O_RDWR, 0o644)
fcntl.flock(drv_fd, fcntl.LOCK_EX)
with TemporaryDirectory() as tmp:
    src = Path(tmp) / "nt.gadt"
    src.write_text("LOCK_SLEEP:{str(nothread_lock)}.cmp:{str(nothread_ready)}\\n", encoding="utf-8")
    subprocess.run([exe, src], text=True, capture_output=True, timeout=1.5)
''', encoding="utf-8")

    orig_thread_start = _threading.Thread.start

    def _refuse_thread(self):
        raise RuntimeError("can't start new thread")

    try:
        _threading.Thread.start = _refuse_thread
        res_nt = run_control_checked(
            nothread_driver, compiler, mode="none", timeout=10,
        )
    finally:
        _threading.Thread.start = orig_thread_start
    assert res_nt.returncode == 0 and res_nt.errors == [], res_nt
    assert nothread_ready.is_file(), "lock-holding child never started under refused Thread.start"
    _wait_for_lock_release(nothread_lock)
    _wait_for_lock_release(Path(f"{nothread_lock}.cmp"))

    # Post-Popen failure inside run_control (simulated via communicate() raising RuntimeError)
    # must close the lifetime pipe and kill the lock-holding driver before propagating.
    fail_lock = work / "post_popen_fail.lock"
    fail_ready = work / "post_popen_fail.ready"
    fail_driver = work / "post_popen_fail_driver.py"
    fail_driver.write_text(f'''"""Stand-in driver that holds a lock until killed."""
import replay_support
replay_support.guard(__name__, __file__, revision="abcdef0", compiler="positional")
import fcntl, os, time
from pathlib import Path
fd = os.open({str(fail_lock)!r}, os.O_CREAT | os.O_RDWR, 0o644)
fcntl.flock(fd, fcntl.LOCK_EX)
ready = Path({str(fail_ready)!r})
tmp = ready.with_name(ready.name + ".tmp")
tmp.write_text("ready\\n", encoding="utf-8")
tmp.replace(ready)
time.sleep(15)
''', encoding="utf-8")

    fail_stderr_path = work / "post_popen_fail.stderr"

    def _failing_communicate_supervisor(*args, **kwargs):
        sup_kwargs = dict(kwargs)
        with open(fail_stderr_path, "w", encoding="utf-8") as stderr_file:
            sup_kwargs["stderr"] = stderr_file
            proc, life_w, status_path = orig_popen_sup(*args, **sup_kwargs)
        orig_comm = proc.communicate

        def _boom(*c_args, **c_kwargs):
            _wait_for_file(fail_ready, timeout=10.0)
            assert _is_lock_held(fail_lock), "driver lock not held before post-Popen error"
            raise RuntimeError("simulated post-Popen failure")

        proc.communicate = _boom
        proc._orig_comm = orig_comm
        return proc, life_w, status_path

    raised = False
    try:
        replay_controls._popen_supervised = _failing_communicate_supervisor
        run_control_checked(fail_driver, compiler, mode="none", timeout=10)
    except RuntimeError as err:
        raised = "simulated post-Popen failure" in str(err)
    finally:
        replay_controls._popen_supervised = orig_popen_sup
    assert raised, "expected simulated post-Popen RuntimeError to propagate"
    _wait_for_lock_release(fail_lock)
    replay_test_support.assert_no_unclosed_file_warning(
        fail_stderr_path.read_text(encoding="utf-8"),
        label="replay_controls.run_control (post-Popen failure)",
    )

    # Post-Popen failure inside _run_supervisor (selector.select raising after child holds lock)
    # must kill the detached process group immediately so the lock is released.
    inner_lock = work / "inner_fail.lock"
    inner_ready = work / "inner_fail.ready"
    inner_status = work / "inner_fail_status.json"
    inner_status.write_bytes(b"")
    life_r, life_w = os.pipe()
    os.set_inheritable(life_r, True)
    inner_child_code = (
        "import fcntl, os, time; from pathlib import Path; "
        f"fd = os.open({str(inner_lock)!r}, os.O_CREAT | os.O_RDWR, 0o644); "
        "fcntl.flock(fd, fcntl.LOCK_EX); "
        f"r = Path({str(inner_ready)!r}); "
        "t = r.with_name(r.name + '.tmp'); t.write_text('ready'); t.replace(r); "
        "time.sleep(15)"
    )
    inner_probe = (
        "import selectors, sys, time\n"
        "from pathlib import Path\n"
        f"sys.path.insert(0, {str(HERE)!r})\n"
        "import replay_controls\n"
        "orig_sel = selectors.DefaultSelector\n"
        "class BoomSel(orig_sel):\n"
        "    def select(self, timeout=None):\n"
        "        if timeout == 0:\n"
        "            return super().select(timeout=0)\n"
        f"        p = Path({str(inner_ready)!r})\n"
        "        deadline = time.monotonic() + 10.0\n"
        "        while not p.is_file() and time.monotonic() < deadline:\n"
        "            time.sleep(0.02)\n"
        "        raise RuntimeError('simulated supervisor loop error')\n"
        "selectors.DefaultSelector = BoomSel\n"
        f"replay_controls._run_supervisor({life_r}, {str(inner_status)!r}, "
        f"[sys.executable, '-B', '-c', {inner_child_code!r}])\n"
    )
    sup = None
    try:
        sup = replay_test_support.popen_python(
            ["-c", inner_probe],
            start_new_session=True,
            pass_fds=(life_r,),
        )
        os.close(life_r)
        life_r = None
        replay_test_support.finish_popen(
            sup, timeout=10, label="replay_controls._run_supervisor"
        )
        sup_rc = sup.returncode
        assert sup_rc == -signal.SIGKILL, sup_rc
        assert inner_ready.is_file(), "inner lock-holding child never started"
        _wait_for_lock_release(inner_lock)
    finally:
        replay_test_support.cleanup_popen(sup, kill_group=True, timeout=5.0)
        if life_r is not None:
            os.close(life_r)
        os.close(life_w)
        replay_controls._unlink_quiet(inner_status)

    # 7. Inherited blocked SIGCHLD must not turn a delayed exit 0 into a timeout.
    delayed_driver = work / "delayed_driver.py"
    delayed_driver.write_text('''"""Stand-in driver that sleeps briefly and exits 0."""
import replay_support
replay_support.guard(__name__, __file__, revision="abcdef0", compiler="positional")
import time
time.sleep(0.15)
print("delayed driver finished")
''', encoding="utf-8")
    blocked_sigchld_code = (
        "import signal, subprocess, sys\n"
        "signal.pthread_sigmask(signal.SIG_BLOCK, {signal.SIGCHLD})\n"
        "res = subprocess.run([\n"
        f"    sys.executable, '-B', {str(REPLAY_CONTROLS)!r},\n"
        f"    '--compiler', {str(compiler)!r}, '--mode', 'none', '--timeout', '5',\n"
        f"    '--json', {str(delayed_driver)!r},\n"
        "], text=True, capture_output=True, timeout=10)\n"
        "sys.stdout.write(res.stdout)\n"
        "sys.stderr.write(res.stderr)\n"
        "sys.exit(res.returncode)\n"
    )
    res_masked = replay_test_support.run_python(
        ["-c", blocked_sigchld_code],
        cwd=HERE,
        timeout=15,
        label="replay_controls.py (blocked SIGCHLD)",
    )
    assert res_masked.returncode == 0, res_masked.stdout + res_masked.stderr
    data_masked = json.loads(res_masked.stdout)
    assert data_masked["timed_out"] is False and data_masked["returncode"] == 0, data_masked

    # 7b. Inherited SIG_IGN on SIGCHLD must be reset to SIG_DFL in _run_supervisor and must
    # not turn SIGKILL (-9) or exit(137) into exit 0.
    def ignored_sigchld(extra_args, env=None):
        ign_code = (
            "import os, signal, sys\n"
            "signal.signal(signal.SIGCHLD, signal.SIG_IGN)\n"
            f"args = [sys.executable, '-B', {str(REPLAY_CONTROLS)!r}, "
            f"'--compiler', {str(compiler)!r}, '--mode', 'none', '--strict', "
            f"*{extra_args!r}, '--json', {str(drv_self)!r}]\n"
            "os.execv(sys.executable, args)\n"
        )
        return replay_test_support.run_python(
            ["-c", ign_code],
            cwd=HERE,
            env=env,
            timeout=15,
            label="replay_controls.py (SIG_IGN SIGCHLD)",
        )

    check_dfl = ["--driver-arg", "--check-sigchld-dfl"]
    for extra_args, expected_rc in (
        ([*check_dfl, "--driver-arg", "--sigkill"], -9),
        (check_dfl, 137),
    ):
        res_ign = ignored_sigchld(extra_args)
        assert res_ign.returncode == 0, res_ign.stdout + res_ign.stderr
        data_ign = json.loads(res_ign.stdout)
        assert data_ign["returncode"] == expected_rc, (expected_rc, data_ign)
        assert "stdout" not in data_ign and "stderr" not in data_ign, data_ign
        assert "driver diagnostic" not in res_ign.stderr, res_ign.stderr

    # The supervisor must have its own stderr before Python runs startup
    # hooks and when it enters _run_supervisor.
    hook = work / "supervisor_hook"
    hook.mkdir()
    (hook / "sitecustomize.py").write_text('''import os, sys

def leak():
    leaked = open(__file__)
    del leaked

def inject(frame, event, arg):
    if event == "call" and frame.f_code.co_name == "_run_supervisor":
        sys.setprofile(None)
        leak()

if sys.argv[1:2] == ["--_supervise"]:
    when = os.environ["LEAK_IN_SUPERVISOR"]
    if when == "_run_supervisor":
        sys.setprofile(inject)
    elif when == "startup":
        leak()
    else:
        print("supervisor diagnostic", file=sys.stderr)
''', encoding="utf-8")
    hook_env = dict(os.environ, PYTHONPATH=str(hook), LEAK_IN_SUPERVISOR="none")
    for when in ("_run_supervisor", "startup"):
        try:
            ignored_sigchld(check_dfl, dict(hook_env, LEAK_IN_SUPERVISOR=when))
        except AssertionError as exc:
            assert replay_test_support.UNCLOSED_FILE_PREFIX in str(exc) and str(hook) in str(exc), exc
        else:
            raise AssertionError(f"--json missed an unclosed file in {when}")
        print(f"JSON replay detected the injected {when} leak under SIGCHLD=SIG_IGN.")

    shown = ignored_sigchld([*check_dfl, "--show-output"], hook_env)
    assert shown.returncode == 0, shown
    assert "supervisor diagnostic" in shown.stderr and "driver diagnostic" not in shown.stderr, shown
    assert json.loads(shown.stdout)["stderr"] == "driver diagnostic\n", shown

    # 8. SIGTERM during _run_child_tied_to_parent's proc.wait() must release the child's lock
    # and exit promptly without deadlocking on CPython 3.9's non-reentrant Popen.wait() lock.
    term_lock = work / "sigterm_shim.lock"
    term_ready = work / "sigterm_shim.ready"
    term_child_code = (
        "import fcntl, os, time; from pathlib import Path; "
        f"fd = os.open({str(term_lock)!r}, os.O_CREAT | os.O_RDWR, 0o644); "
        "fcntl.flock(fd, fcntl.LOCK_EX); "
        f"r = Path({str(term_ready)!r}); "
        "t = r.with_name(r.name + '.tmp'); t.write_text('ready'); t.replace(r); "
        "time.sleep(15)"
    )
    term_shim_code = (
        "import sys\n"
        f"sys.path.insert(0, {str(HERE)!r})\n"
        "import replay_controls\n"
        f"replay_controls._run_child_tied_to_parent([sys.executable, '-B', '-c', {term_child_code!r}], "
        f"status_dir={str(work)!r})\n"
    )
    shim_proc = replay_test_support.popen_python(["-c", term_shim_code])
    try:
        _wait_for_file(term_ready, timeout=10.0)
        assert _is_lock_held(term_lock), "child lock was not held before SIGTERM"
        shim_proc.send_signal(signal.SIGTERM)
        replay_test_support.finish_popen(
            shim_proc, timeout=5.0, label="replay_controls._run_child_tied_to_parent"
        )
        shim_rc = shim_proc.returncode
    finally:
        replay_test_support.cleanup_popen(shim_proc, timeout=5.0)
    assert shim_rc == 128 + signal.SIGTERM, shim_rc
    _wait_for_lock_release(term_lock)

    # 9. A failing mkstemp in _popen_supervised must not leak pipe descriptors.
    import errno as _errno
    orig_mkstemp = replay_controls.tempfile.mkstemp

    def _enospc_mkstemp(*_args, **_kwargs):
        raise OSError(_errno.ENOSPC, "No space left on device")

    probe_before = os.dup(0)
    os.close(probe_before)
    try:
        replay_controls.tempfile.mkstemp = _enospc_mkstemp
        for _ in range(4):
            enospc_hit = False
            try:
                replay_controls._popen_supervised([sys.executable, "-c", "pass"])
            except OSError as err:
                enospc_hit = err.errno == _errno.ENOSPC
            assert enospc_hit, "expected OSError(ENOSPC) from mkstemp"
    finally:
        replay_controls.tempfile.mkstemp = orig_mkstemp
    probe_after = os.dup(0)
    os.close(probe_after)
    assert probe_after == probe_before, f"leaked {probe_after - probe_before} fd(s) on mkstemp failure"

    # 10. Compiler resolution follows POSIX path semantics:
    # - explicit relative --compiler ./invargent runs the local binary (never PATH) and fails
    #   closed when missing;
    # - bare --compiler invargent resolves on PATH even when cwd holds a distinct local
    #   executable or a same-named directory.
    path_bin = work / "path_compiler_bin"
    local_dir = work / "local_compiler_dir"
    dir_shadow_cwd = work / "dir_shadow_cwd"
    path_bin.mkdir()
    local_dir.mkdir()
    (dir_shadow_cwd / "invargent").mkdir(parents=True)
    who_ran = work / "compiler_who_ran.txt"

    def _write_tagged_compiler(dest, tag):
        dest.write_text(
            f"#!{sys.executable}\n"
            "import os, sys\n"
            f"with open({str(who_ran)!r}, 'a', encoding='utf-8') as h: h.write({tag!r} + '\\n')\n"
            f"os.execv({str(compiler)!r}, [{str(compiler)!r}, *sys.argv[1:]])\n",
            encoding="utf-8",
        )
        dest.chmod(0o755)

    path_comp = path_bin / "invargent"
    local_comp = local_dir / "invargent"
    _write_tagged_compiler(path_comp, "PATH")
    _write_tagged_compiler(local_comp, "LOCAL")
    comp_env = dict(os.environ, PATH=f"{path_bin}{os.pathsep}{os.environ.get('PATH', '')}")

    # Explicit ./invargent selects LOCAL.
    who_ran.unlink(missing_ok=True)
    res_local = run_stall_cli(
        work,
        ["--compiler", "./invargent", "--mode", "none", "--json", str(work / "fixed_driver.py")],
        cwd=local_dir,
        env=comp_env,
    )
    assert res_local.returncode == 0, res_local.stdout + res_local.stderr
    assert set(who_ran.read_text(encoding="utf-8").splitlines()) == {"LOCAL"}, who_ran.read_text()

    # Bare invargent from local_dir (with distinct local executable) selects PATH.
    who_ran.unlink(missing_ok=True)
    res_bare_exec = run_stall_cli(
        work,
        ["--compiler", "invargent", "--mode", "none", "--json", str(work / "fixed_driver.py")],
        cwd=local_dir,
        env=comp_env,
    )
    assert res_bare_exec.returncode == 0, res_bare_exec.stdout + res_bare_exec.stderr
    assert set(who_ran.read_text(encoding="utf-8").splitlines()) == {"PATH"}, who_ran.read_text()

    # Bare invargent from dir_shadow_cwd (with same-named ./invargent/ directory) selects PATH.
    who_ran.unlink(missing_ok=True)
    res_bare_dir = run_stall_cli(
        work,
        ["--compiler", "invargent", "--mode", "none", "--json", str(work / "fixed_driver.py")],
        cwd=dir_shadow_cwd,
        env=comp_env,
    )
    assert res_bare_dir.returncode == 0, res_bare_dir.stdout + res_bare_dir.stderr
    assert set(who_ran.read_text(encoding="utf-8").splitlines()) == {"PATH"}, who_ran.read_text()

    # Missing explicit ./invargent fails closed instead of falling back to PATH.
    local_comp.unlink()
    res_missing_local = run_cli(
        ["--compiler", "./invargent", "--mode", "none", "--json", str(work / "fixed_driver.py")],
        cwd=local_dir,
        env=comp_env,
    )
    assert res_missing_local.returncode == 2 and "compiler not found" in res_missing_local.stderr, (
        res_missing_local.returncode, res_missing_local.stderr
    )

    # A compiler path without execute permission is refused by the shared check.
    local_comp.write_text("", encoding="utf-8")
    local_comp.chmod(0o644)
    res_non_exec = run_cli(
        ["--compiler", "./invargent", "--mode", "none", "--json", str(work / "fixed_driver.py")],
        cwd=local_dir,
        env=comp_env,
    )
    assert (
        res_non_exec.returncode == 2
        and f"not an executable file: {local_comp.resolve()}" in res_non_exec.stderr
    ), (res_non_exec.returncode, res_non_exec.stderr)


def test_stall_timeout(work, compiler, fixed_driver):
    # 1. Absent by default; an inherited JCA_COMPILER_TIMEOUT_S does not leak into runs.
    leaked_env = dict(os.environ, JCA_COMPILER_TIMEOUT_S="0.2")
    res_default = run_stall_cli(work, [
        "--compiler", str(compiler),
        "--mode", "stall",
        "--program", "alpha",
        "--option", "-overwrite_ml",
        str(fixed_driver),
    ], env=leaked_env)
    assert res_default.returncode == 0, res_default.stdout + res_default.stderr
    assert "stall_timeout=" not in res_default.stdout, res_default.stdout
    assert "no answer within 1 s" in res_default.stdout, res_default.stdout

    res_default_json = run_stall_cli(work, [
        "--compiler", str(compiler),
        "--mode", "stall",
        "--program", "alpha",
        "--option", "-overwrite_ml",
        "--json",
        str(fixed_driver),
    ], env=leaked_env)
    assert res_default_json.returncode == 0, res_default_json.stdout + res_default_json.stderr
    assert json.loads(res_default_json.stdout)["stall_timeout"] is None

    # 2. Stand-in driver with a 180 s compiler timeout (and a direct compiler_timeout() call
    # like thesis-review-61.py) times out in 0.5 s under --stall-timeout 0.5 even with
    # --check-timeout 60000, and names the value in both text and JSON outputs.
    long_driver = work / "long_timeout_driver.py"
    long_driver.write_text('''"""Stand-in driver with 180 s timeout and direct compiler_timeout call."""
import replay_support
replay_support.guard(__name__, __file__, revision="abcdef0", compiler="positional")
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

exe = Path(sys.argv[1]).resolve(strict=True)
with TemporaryDirectory() as tmp:
    out = Path(tmp)
    for name, cap in (("alpha", 180), ("beta", replay_support.compiler_timeout(60, default_ms=10000))):
        src = out / f"{name}.gadt"
        src.write_text("ok", encoding="utf-8")
        res = subprocess.run([exe, "-overwrite_ml", src], text=True, capture_output=True, timeout=cap)
        if res.returncode:
            raise RuntimeError(f"{name} failed (rc={res.returncode})")
        else:
            subprocess.run(["ocaml", str(src.with_suffix(".ml"))], text=True, capture_output=True, check=True, timeout=15)
print("long timeout driver finished")
''', encoding="utf-8")

    res_text = run_stall_cli(work, [
        "--compiler", str(compiler),
        "--mode", "stall",
        "--stall-timeout", "0.5",
        "--check-timeout", "60000",
        "--program", "alpha",
        str(long_driver),
    ])
    assert res_text.returncode == 0, res_text.stdout + res_text.stderr
    assert "mode=stall, stall_timeout=0.5 s," in res_text.stdout, res_text.stdout
    assert "no answer within 0.5 s" in res_text.stdout, res_text.stdout

    res_json = run_stall_cli(work, [
        "--compiler", str(compiler),
        "--mode", "stall",
        "--stall-timeout", "0.5",
        "--check-timeout", "60000",
        "--program", "beta",
        "--json",
        str(long_driver),
    ])
    assert res_json.returncode == 0, res_json.stdout + res_json.stderr
    data = json.loads(res_json.stdout)
    assert data["stall_timeout"] == 0.5, data
    assert len(data["injected"]) == 1 and data["injected"][0]["stalled"] is True, data["injected"]
    assert len(data["ocaml_runs"]) == 1, data["ocaml_runs"]
    differing = [p for p in data["report"]["programs"] if p["status"] == "differs"]
    assert len(differing) == 1 and "beta" in differing[0]["label"], differing
    assert any("no answer within 0.5 s" in d for d in differing[0]["differences"]), differing

    # Integer value formats without a trailing .0 in text output.
    res_int = run_stall_cli(work, [
        "--compiler", str(compiler),
        "--mode", "stall",
        "--stall-timeout", "1",
        "--program", "alpha",
        str(long_driver),
    ])
    assert res_int.returncode == 0, res_int.stdout + res_int.stderr
    assert "mode=stall, stall_timeout=1 s," in res_int.stdout, res_int.stdout
    assert "no answer within 1 s" in res_int.stdout, res_int.stdout

    # 3. Strict mode also honors --stall-timeout through replay_support.guard().
    res_strict = run_stall_cli(work, [
        "--compiler", str(compiler),
        "--mode", "stall",
        "--stall-timeout", "0.5",
        "--strict",
        "--program", "alpha",
        "--show-output",
        "--json",
        str(long_driver),
    ])
    assert res_strict.returncode == 0, res_strict.stdout + res_strict.stderr
    strict_data = json.loads(res_strict.stdout)
    assert strict_data["stall_timeout"] == 0.5, strict_data
    assert strict_data["revision"] is None and strict_data["returncode"] == 1, strict_data
    assert strict_data["injected"][0]["stalled"] is True, strict_data["injected"]
    assert "TimeoutExpired" in strict_data["stderr"] and "0.5" in strict_data["stderr"], strict_data["stderr"]

    # 3b. Drivers that omit timeout= on subprocess.run (such as thesis-review-54.py) still
    # time out at --stall-timeout in both report mode and strict mode.
    no_timeout_driver = work / "no_timeout_driver.py"
    no_timeout_driver.write_text('''"""Stand-in driver compiling without a subprocess timeout."""
import replay_support
replay_support.guard(__name__, __file__, revision="abcdef0", compiler="positional")
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

exe = Path(sys.argv[1]).resolve(strict=True)
with TemporaryDirectory() as tmp:
    src = Path(tmp) / "alpha.gadt"
    src.write_text("ok", encoding="utf-8")
    res = subprocess.run([exe, "-overwrite_ml", src], text=True, capture_output=True)
    if res.returncode:
        raise RuntimeError(f"alpha failed (rc={res.returncode})")
    else:
        subprocess.run(["ocaml", str(src.with_suffix(".ml"))], text=True, capture_output=True, check=True, timeout=15)
print("no timeout driver finished")
''', encoding="utf-8")

    res_notimeout = run_stall_cli(work, [
        "--compiler", str(compiler),
        "--mode", "stall",
        "--stall-timeout", "0.5",
        "--program", "alpha",
        "--json",
        str(no_timeout_driver),
    ])
    assert res_notimeout.returncode == 0, res_notimeout.stdout + res_notimeout.stderr
    notimeout_data = json.loads(res_notimeout.stdout)
    assert notimeout_data["stall_timeout"] == 0.5, notimeout_data
    assert notimeout_data["injected"][0]["stalled"] is True, notimeout_data["injected"]
    assert notimeout_data["ocaml_runs"] == [], notimeout_data["ocaml_runs"]
    assert any(
        "no answer within 0.5 s" in d
        for p in notimeout_data["report"]["programs"] if p["status"] == "differs"
        for d in p["differences"]
    ), notimeout_data["report"]

    res_notimeout_strict = run_stall_cli(work, [
        "--compiler", str(compiler),
        "--mode", "stall",
        "--stall-timeout", "0.5",
        "--strict",
        "--program", "alpha",
        "--show-output",
        "--json",
        str(no_timeout_driver),
    ])
    assert res_notimeout_strict.returncode == 0, res_notimeout_strict.stdout + res_notimeout_strict.stderr
    notimeout_strict = json.loads(res_notimeout_strict.stdout)
    assert notimeout_strict["returncode"] == 1 and "TimeoutExpired" in notimeout_strict["stderr"], notimeout_strict

    # 4. Invalid CLI and Python API arguments fail closed.
    for bad_args in (
        ["--mode", "none", "--stall-timeout", "1"],
        ["--mode", "reject", "--program", "alpha", "--stall-timeout", "1"],
        ["--mode", "stall", "--program", "alpha", "--stall-timeout", "0"],
        ["--mode", "stall", "--program", "alpha", "--stall-timeout", "-2"],
        ["--mode", "stall", "--program", "alpha", "--stall-timeout", "nan"],
        ["--mode", "stall", "--program", "alpha", "--stall-timeout", "inf"],
        ["--mode", "stall", "--program", "alpha", "--stall-timeout", "abc"],
    ):
        bad_res = run_cli(["--compiler", str(compiler), *bad_args, str(long_driver)])
        assert bad_res.returncode == 2, (bad_args, bad_res.returncode, bad_res.stderr)

    for bad_kw in (
        dict(mode="reject", stall_timeout=1),
        dict(mode="stall", stall_timeout=True),
        dict(mode="stall", stall_timeout=0),
        dict(mode="stall", stall_timeout=-1),
        dict(mode="stall", stall_timeout=float("nan")),
    ):
        try:
            replay_controls.run_control(
                long_driver, compiler, target=replay_controls.Target(program="alpha"), **bad_kw
            )
        except ValueError:
            pass
        else:
            raise AssertionError(f"expected ValueError for {bad_kw!r}")

    # 5. Runtime cap acknowledgment catches missing or partial support and follows Python's
    # real import resolution.
    support_src = REPLAY_SUPPORT.read_text(encoding="utf-8")
    old_support = support_src.replace(
        "def _env_compiler_timeout_s():",
        "def _env_compiler_timeout_s():\n    return None\n\ndef _unused_env_compiler_timeout_s():",
        1,
    )
    assert old_support != support_src
    # Partial support: honors JCA_COMPILER_TIMEOUT_S when timeout= is passed, but leaves
    # calls omitting timeout= uncapped (and unacknowledged).
    partial_support = support_src.replace(
        "def _apply_compiler_timeout(args, kwargs):",
        "def _apply_compiler_timeout(args, kwargs):\n"
        "    if kwargs.get('timeout') is not None:\n"
        "        kwargs['timeout'] = compiler_timeout(kwargs['timeout'], args[1:])\n"
        "    return\n\n"
        "def _unused_apply_compiler_timeout(args, kwargs):",
        1,
    )
    assert partial_support != support_src

    repo = work / "stall_repo"
    collab = repo / "jca" / "agent-collab"
    collab.mkdir(parents=True)
    shutil.copyfile(REPLAY_CONTROLS, collab / "replay_controls.py")
    shutil.copyfile(REPLAY_INSTRUMENTED, collab / "replay_instrumented.py")
    (collab / "long_timeout_driver.py").write_text(long_driver.read_text(encoding="utf-8"), encoding="utf-8")
    (collab / "no_timeout_driver.py").write_text(no_timeout_driver.read_text(encoding="utf-8"), encoding="utf-8")

    git_env = dict(
        os.environ,
        GIT_AUTHOR_NAME="Test",
        GIT_AUTHOR_EMAIL="test@example.com",
        GIT_COMMITTER_NAME="Test",
        GIT_COMMITTER_EMAIL="test@example.com",
        GIT_CONFIG_GLOBAL="/dev/null",
        GIT_CONFIG_SYSTEM="/dev/null",
    )

    def _git_commit_support(content, msg):
        (collab / "replay_support.py").write_text(content, encoding="utf-8")
        subprocess.run(["git", "add", "."], cwd=repo, env=git_env, check=True)
        subprocess.run(["git", "-c", "commit.gpgsign=false", "commit", "-q", "-m", msg],
                       cwd=repo, env=git_env, check=True)
        return subprocess.run(
            ["git", "rev-parse", "HEAD"], cwd=repo, env=git_env, text=True, capture_output=True, check=True
        ).stdout.strip()

    subprocess.run(["git", "init", "-q"], cwd=repo, env=git_env, check=True)
    old_rev = _git_commit_support(old_support, "old support")
    partial_rev = _git_commit_support(partial_support, "partial support")
    _git_commit_support(support_src, "full support")

    # 5a. --compare-base against old support (no cap) and partial support (skips timeout=None)
    # refuses before sleeping instead of hanging until --timeout.
    for rev, drv in ((old_rev, "jca/agent-collab/long_timeout_driver.py"),
                     (partial_rev, "jca/agent-collab/no_timeout_driver.py")):
        res_bad_base = run_stall_cli(
            work,
            [
                "--compiler", str(compiler),
                "--mode", "stall",
                "--stall-timeout", "0.5",
                "--program", "alpha",
                "--compare-base", rev,
                "--json",
                drv,
            ],
            cwd=repo,
            script=collab / "replay_controls.py",
        )
        assert res_bad_base.returncode == 2, (rev, res_bad_base.returncode, res_bad_base.stdout, res_bad_base.stderr)
        bad_base, good_wt = json.loads(res_bad_base.stdout)
        assert bad_base["timed_out"] is False, bad_base
        assert bad_base["injected"][0]["injected_ok"] is False, bad_base["injected"]
        assert bad_base["injected"][0].get("stalled") is not True, bad_base["injected"]
        assert any("was not applied by replay_support.compiler_timeout" in e for e in bad_base["errors"]), bad_base
        assert good_wt["errors"] == [] and good_wt["injected"][0]["stalled"] is True, good_wt

    # 5b. --compare-base against full support succeeds on both legs under --check-timeout 60000,
    # even when the compile alone outlasts the 0.5 s stall, as it can on a loaded box.
    slow_source = STANDIN_COMPILER.replace(
        "args = sys.argv[1:]\n", "args = sys.argv[1:]\ntime.sleep(1)\n", 1
    )
    assert slow_source != STANDIN_COMPILER
    slow_compiler = work / "slow_standin_compiler"
    slow_compiler.write_text(slow_source, encoding="utf-8")
    slow_compiler.chmod(0o755)
    res_new_base = run_stall_cli(
        work,
        [
            "--compiler", str(slow_compiler),
            "--mode", "stall",
            "--stall-timeout", "0.5",
            "--check-timeout", "60000",
            "--program", "alpha",
            "--compare-base", "HEAD",
            "--json",
            "jca/agent-collab/long_timeout_driver.py",
        ],
        cwd=repo,
        script=collab / "replay_controls.py",
    )
    assert res_new_base.returncode == 0, res_new_base.stdout + res_new_base.stderr
    base_res, wt_res = json.loads(res_new_base.stdout)
    for item in (base_res, wt_res):
        assert item["stall_timeout"] == 0.5, item
        assert item["injected"][0]["stalled"] is True, item
        assert any(
            "no answer within 0.5 s" in d
            for p in item["report"]["programs"] if p["status"] == "differs"
            for d in p["differences"]
        ), item["report"]

    # 5c. A nested driver (like refined-datatypes/replay.py) that prepends its own older
    # checkout's agent-collab directory to sys.path fails closed before sleeping, even when
    # JCA_COMPILER_TIMEOUT_APPLIED_S is leaked in the caller's environment.
    nested_root = work / "old_nested_checkout"
    nested_sub = nested_root / "refined-datatypes"
    nested_sub.mkdir(parents=True)
    (nested_root / "replay_support.py").write_text(old_support, encoding="utf-8")
    nested_driver = nested_sub / "replay.py"
    nested_driver.write_text('''"""Stand-in nested driver prepending its own parent checkout before importing replay_support."""
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
import replay_support
replay_support.guard(__name__, __file__, revision="abcdef0", compiler="positional")
import subprocess
from tempfile import TemporaryDirectory

exe = Path(sys.argv[1]).resolve(strict=True)
with TemporaryDirectory() as tmp:
    src = Path(tmp) / "unique.gadt"
    src.write_text("ok", encoding="utf-8")
    subprocess.run([exe, "-overwrite_ml", src], text=True, capture_output=True)
''', encoding="utf-8")
    spoof_env = dict(os.environ, JCA_COMPILER_TIMEOUT_APPLIED_S="0.1")
    res_nested = run_stall_cli(work, [
        "--compiler", str(compiler),
        "--mode", "stall",
        "--stall-timeout", "0.5",
        "--program", "unique",
        "--json",
        str(nested_driver),
    ], env=spoof_env)
    assert res_nested.returncode == 2, (res_nested.returncode, res_nested.stdout, res_nested.stderr)
    nested_data = json.loads(res_nested.stdout)
    assert nested_data["timed_out"] is False, nested_data
    assert nested_data["injected"][0]["injected_ok"] is False, nested_data["injected"]
    assert any("was not applied by replay_support.compiler_timeout" in e for e in nested_data["errors"]), nested_data

    # 5d. An external driver beside an older sibling replay_support.py fails closed normally,
    # and succeeds under PYTHONSAFEPATH=1 where Python skips the script directory and imports
    # head's replay_support.py from PYTHONPATH.
    shadow_dir = work / "shadow_old_checkout"
    shadow_dir.mkdir()
    (shadow_dir / "replay_support.py").write_text(old_support, encoding="utf-8")
    shadow_driver = shadow_dir / "no_timeout_driver.py"
    shadow_driver.write_text(no_timeout_driver.read_text(encoding="utf-8"), encoding="utf-8")

    normal_env = dict(os.environ)
    normal_env.pop("PYTHONSAFEPATH", None)
    res_shadow = run_stall_cli(work, [
        "--compiler", str(compiler),
        "--mode", "stall",
        "--stall-timeout", "0.5",
        "--program", "alpha",
        "--json",
        str(shadow_driver),
    ], env=normal_env)
    assert res_shadow.returncode == 2, (res_shadow.returncode, res_shadow.stdout, res_shadow.stderr)
    shadow_data = json.loads(res_shadow.stdout)
    assert shadow_data["timed_out"] is False, shadow_data
    assert any("was not applied by replay_support.compiler_timeout" in e for e in shadow_data["errors"]), shadow_data

    if sys.version_info >= (3, 11):
        safepath_env = dict(normal_env, PYTHONSAFEPATH="1")
        res_safepath = run_stall_cli(work, [
            "--compiler", str(compiler),
            "--mode", "stall",
            "--stall-timeout", "0.5",
            "--program", "alpha",
            "--json",
            str(shadow_driver),
        ], env=safepath_env)
        assert res_safepath.returncode == 0, (
            res_safepath.returncode, res_safepath.stdout, res_safepath.stderr
        )
        safepath_data = json.loads(res_safepath.stdout)
        assert safepath_data["stall_timeout"] == 0.5, safepath_data
        assert safepath_data["injected"][0]["stalled"] is True, safepath_data["injected"]
        assert any(
            "no answer within 0.5 s" in d
            for p in safepath_data["report"]["programs"] if p["status"] == "differs"
            for d in p["differences"]
        ), safepath_data["report"]


def test_run_cli_leak_check(work, compiler):
    # Negative control: a child that leaks an open file exits 0, yet run_cli,
    # popen_python/finish_popen, and run_control_checked fail on the
    # ResourceWarning line emitted by the finalizer, while preserving caller
    # env vars and non-leaking failing-child stderr.
    clean_script = work / "clean_cli.py"
    clean_script.write_text(
        "import os\n"
        "with open(__file__, encoding='utf-8'):\n"
        "    pass\n"
        "print(os.environ.get('RUN_CLI_PROBE', ''))\n",
        encoding="utf-8",
    )
    failing_script = work / "failing_cli.py"
    failing_script.write_text(
        "import sys\n"
        "print('expected cli failure', file=sys.stderr)\n"
        "sys.exit(2)\n",
        encoding="utf-8",
    )
    leaking_script = work / "leaking_cli.py"
    leaking_script.write_text(
        "leaked = open(__file__, encoding='utf-8')\n"
        "del leaked\n",
        encoding="utf-8",
    )
    custom_env = {k: v for k, v in os.environ.items() if k != "PYTHONWARNINGS"}
    custom_env["RUN_CLI_PROBE"] = "kept"
    env_variants = (
        ("default env", None),
        ("env without PYTHONWARNINGS", custom_env),
        (
            "env ignoring ResourceWarning",
            dict(custom_env, PYTHONWARNINGS="ignore::ResourceWarning"),
        ),
    )
    res = run_cli([], script=clean_script)
    assert res.returncode == 0, res
    custom_env_before = dict(custom_env)
    res_env = run_cli([], env=custom_env, script=clean_script)
    assert res_env.returncode == 0, res_env
    assert res_env.stdout.strip() == "kept", res_env.stdout
    assert custom_env == custom_env_before, "run_cli mutated caller env"

    res_fail = run_cli([], script=failing_script)
    assert res_fail.returncode == 2, res_fail
    assert "expected cli failure" in res_fail.stderr, res_fail.stderr

    for label, call_env in env_variants:
        try:
            run_cli([], env=call_env, script=leaking_script)
        except AssertionError as exc:
            assert replay_test_support.UNCLOSED_FILE_PREFIX in str(exc), (label, exc)
        else:
            raise AssertionError(
                f"run_cli did not fail on a leaking child ({label})"
            )

    # Negative control for the Popen path used by signal and supervision tests.
    for label, call_env in env_variants:
        proc = replay_test_support.popen_python([leaking_script], env=call_env)
        try:
            try:
                replay_test_support.finish_popen(proc, timeout=5.0, label="leaking popen")
            except AssertionError as exc:
                assert replay_test_support.UNCLOSED_FILE_PREFIX in str(exc), (label, exc)
            else:
                raise AssertionError(
                    f"finish_popen did not fail on a leaking child ({label})"
                )
        finally:
            replay_test_support.cleanup_popen(proc, timeout=5.0)

    # Negative control for in-process run_control_checked with a leaking driver.
    leaking_driver = work / "leaking_driver.py"
    leaking_driver.write_text(
        '"""Stand-in driver that leaks an open file and exits 0."""\n'
        'import replay_support\n'
        'replay_support.guard(__name__, __file__, revision="abcdef0", compiler="positional")\n'
        'leaked = open(__file__, encoding="utf-8")\n'
        'del leaked\n',
        encoding="utf-8",
    )
    saved_pw = os.environ.get("PYTHONWARNINGS")
    try:
        for label, pw in (
            ("unset PYTHONWARNINGS", None),
            ("ignore::ResourceWarning", "ignore::ResourceWarning"),
        ):
            if pw is None:
                os.environ.pop("PYTHONWARNINGS", None)
            else:
                os.environ["PYTHONWARNINGS"] = pw
            try:
                run_control_checked(leaking_driver, compiler, mode="none", timeout=10)
            except AssertionError as exc:
                assert replay_test_support.UNCLOSED_FILE_PREFIX in str(exc), (label, exc)
            else:
                raise AssertionError(
                    f"run_control_checked did not fail on a leaking driver ({label})"
                )
            assert os.environ.get("PYTHONWARNINGS") == pw, (
                f"run_control_checked did not restore PYTHONWARNINGS ({label})"
            )
    finally:
        if saved_pw is None:
            os.environ.pop("PYTHONWARNINGS", None)
        else:
            os.environ["PYTHONWARNINGS"] = saved_pw


def test_review_52_verification(work):
    """Verify thesis-review-52.py's verification() on current, historical, and broken exports."""
    fake = work / "review52_compiler"
    fake.write_text('''#!/usr/bin/env python3
import json
import os
from pathlib import Path
import sys

mode = os.environ["REVIEW52_FAKE_MODE"]
trace = Path(os.environ["REVIEW52_FAKE_TRACE"])
args = sys.argv[1:]
overwrite = "-overwrite_ml" in args
target = Path(args[args.index("-ml_file") + 1])
source = Path(args[-1])
failed = target.with_name(target.name + ".failed")
default_ml = source.with_suffix(".ml")
default_failed = default_ml.with_name(default_ml.name + ".failed")
gadti = source.with_suffix(".gadti")

with open(trace, "a", encoding="utf-8") as handle:
    handle.write(json.dumps({"target": str(target), "overwrite": overwrite}) + "\\n")

gadti.write_text("val bad : Bool\\n", encoding="utf-8")

if overwrite:
    body = "let () = exit 3\\n" if mode == "recovered_tamper" else "let () = ()\\n"
    target.write_text(body, encoding="utf-8")
    if mode == "recovered_stray_default_failed":
        default_failed.write_text("(* stray *)\\n", encoding="utf-8")
    regen_path = f"{target}.other" if mode == "recovered_regen_prefix" else target
    print(f"InvarGenT: Regenerated file {regen_path}")
    sys.exit(0)

if target.exists():
    if mode == "protected_overwrites":
        target.write_text("(* clobbered *)\\n", encoding="utf-8")
        print(f"InvarGenT: File {target} not generated or verified, use option -overwrite_ml")
        sys.exit(0)
    if mode == "protected_silent_zero":
        sys.exit(0)
    if mode in ("historical", "false_success_protected_historical"):
        print(f"InvarGenT: File {target} not generated, use option -overwrite_ml")
        sys.exit(0 if mode == "false_success_protected_historical" else 2)
    print(f"InvarGenT: File {target} not generated or verified, use option -overwrite_ml")
    sys.exit(0)

# Initial failing export (`bad`).
if mode == "wrong_path_regen_name":
    regen_path = default_ml
elif mode == "wrong_path_regen_prefix":
    regen_path = failed
else:
    regen_path = target
print(f"InvarGenT: Regenerated file {regen_path}")
bad_code = "(* wrong *)\\n" if mode == "wrong_contents" else "type num = float\\ntype integer = int\\nlet bad : bool = 0\\n"
if mode in ("historical", "intermediate", "false_success_protected_historical"):
    target.write_text(bad_code, encoding="utf-8")
    sys.exit(2)
if mode == "missing_artifact_historical":
    sys.exit(2)
if mode == "wrong_path_could_not_move":
    target.write_text(bad_code, encoding="utf-8")
    print(
        f"InvarGenT: Wrote interface {gadti}, but OCaml export {target} did not compile. "
        f"Could not move {target} to {failed} (denied) and left {target} in place."
    )
    sys.exit(2)
if mode == "wrong_path_default":
    default_failed.write_text(bad_code, encoding="utf-8")
    print(
        f"InvarGenT: Wrote interface {gadti}, but OCaml export {target} did not compile. "
        f"Moved the failed export to {default_failed}."
    )
    sys.exit(2)
if mode == "wrong_path_unreported_move":
    failed.write_text(bad_code, encoding="utf-8")
    sys.exit(2)

# Current-style displaced export and its negative controls.
if mode != "missing_artifact_moved":
    failed.write_text(bad_code, encoding="utf-8")
if mode == "wrong_path_both_files":
    target.write_text(bad_code, encoding="utf-8")
if mode == "wrong_path_stray_default":
    default_failed.write_text(bad_code, encoding="utf-8")
print(
    f"InvarGenT: Wrote interface {gadti}, but OCaml export {target} did not compile. "
    f"Moved the failed export to {failed}."
)
sys.exit(0 if mode == "false_success_bad" else 2)
''', encoding="utf-8")
    fake.chmod(0o755)

    runner = work / "run_review52_verification.py"
    runner.write_text(f'''import json
import os
from pathlib import Path
import runpy
import subprocess
import sys

sys.path.insert(0, {str(HERE)!r})
ns = runpy.run_path({str(HERE / "thesis-review-52.py")!r})
verification = ns["verification"]
fake = Path({str(fake)!r})
trace = Path({str(work / "review52_trace.jsonl")!r})

for mode in ("current", "historical", "intermediate"):
    trace.write_text("", encoding="utf-8")
    os.environ["REVIEW52_FAKE_MODE"] = mode
    os.environ["REVIEW52_FAKE_TRACE"] = str(trace)
    verification(fake)
    calls = [json.loads(line) for line in trace.read_text(encoding="utf-8").splitlines() if line]
    assert len(calls) == 3, (mode, calls)
    assert all(" " in c["target"] for c in calls), (mode, calls)

expected_failures = (
    ("missing_artifact_moved", AssertionError, 1),
    ("missing_artifact_historical", AssertionError, 1),
    ("wrong_path_regen_name", AssertionError, 1),
    ("wrong_path_regen_prefix", AssertionError, 1),
    ("wrong_path_default", AssertionError, 1),
    ("wrong_path_stray_default", AssertionError, 1),
    ("wrong_path_both_files", AssertionError, 1),
    ("wrong_path_unreported_move", AssertionError, 1),
    ("wrong_path_could_not_move", AssertionError, 1),
    ("false_success_bad", AssertionError, 1),
    ("wrong_contents", AssertionError, 1),
    ("false_success_protected_historical", AssertionError, 2),
    ("protected_overwrites", AssertionError, 2),
    ("protected_silent_zero", AssertionError, 2),
    ("recovered_regen_prefix", AssertionError, 3),
    ("recovered_stray_default_failed", AssertionError, 3),
    ("recovered_tamper", subprocess.CalledProcessError, 3),
)
for mode, exc_type, expected_calls in expected_failures:
    trace.write_text("", encoding="utf-8")
    os.environ["REVIEW52_FAKE_MODE"] = mode
    os.environ["REVIEW52_FAKE_TRACE"] = str(trace)
    try:
        verification(fake)
    except exc_type:
        calls = [json.loads(line) for line in trace.read_text(encoding="utf-8").splitlines() if line]
        assert len(calls) == expected_calls, (mode, len(calls), expected_calls, calls)
    else:
        raise AssertionError(f"verification() accepted broken mode {{mode!r}}")
''', encoding="utf-8")

    res = replay_test_support.run_python([runner], label="review52 verification test")
    assert res.returncode == 0, res.stdout + res.stderr
    assert res.stdout.count(
        "Verified target paths with spaces, OCaml failure status, and preservation of existing output."
    ) == 3, res.stdout


def test_replay_all_registration():
    spec = importlib.util.spec_from_file_location("replay_all_check", REPLAY_ALL)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    for helper in ("replay_controls.py", "replay_test_support.py"):
        assert helper in mod.SELF, helper
        planned_self, skipped_self = mod.plan_python_checks(None, lambda n, h=helper: n == h)
        assert planned_self == [] and skipped_self == [], (helper, planned_self, skipped_self)
    planned_test, skipped_test = mod.plan_python_checks(None, lambda n: n == "replay_controls_test.py")
    assert [name for name, _ in planned_test] == ["replay_controls_test.py"] and skipped_test == []


def find_tests():
    """Return the top-level test_* functions by name, in file order.

    Read from the source, because a second definition of a name replaces the first
    in the module without a trace. Refuses a test_* name of the module that is not
    a top-level function.
    """
    tests = {}
    for node in ast.parse(Path(__file__).read_text(encoding="utf-8")).body:
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)) and node.name.startswith("test_"):
            assert node.name not in tests, f"{node.name} is defined twice"
            tests[node.name] = globals()[node.name]
    missed = [name for name in globals() if name.startswith("test_") and name not in tests]
    assert not missed, f"not a top-level function: {', '.join(missed)}"
    return tests


def main():
    tests = find_tests()
    parser = argparse.ArgumentParser(
        description="Test replay_controls.py with stand-in compilers and drivers.",
        epilog="tests: " + ", ".join(tests),
    )
    parser.add_argument("tests", nargs="*", metavar="test", help="run only this test (default: all)")
    chosen = parser.parse_args().tests
    unknown = [name for name in chosen if name not in tests]
    if unknown:
        parser.error(f"unknown test: {', '.join(unknown)} (known: {', '.join(tests)})")

    assert shutil.which("ocaml"), "ocaml must be on PATH to run replay_controls_test.py"
    with TemporaryDirectory(prefix="replay-controls-test-") as tmp:
        work = Path(tmp)
        compiler = work / "standin_compiler"
        compiler.write_text(STANDIN_COMPILER, encoding="utf-8")
        compiler.chmod(0o755)
        fixed_driver = work / "fixed_driver.py"
        fixed_driver.write_text(FIXED_DRIVER, encoding="utf-8")
        write_stall_clock_hook(work)

        setup = {"work": work, "compiler": compiler, "fixed_driver": fixed_driver}
        for name, test in tests.items():
            if not chosen or name in chosen:
                result = test(*(setup[parameter] for parameter in inspect.signature(test).parameters))
                # Calling a generator or an async function returns an object and runs none of its body.
                assert result is None, f"{name} returned {result!r}, not None"

    if chosen:
        print("Ran only the chosen tests: " + ", ".join(name for name in tests if name in chosen))
        return
    print(
        "Injected-failure controls pass on all six modes, option targeting, "
        "fail-closed misses, .ml write auditing, ocaml attribution, and git-archive base comparisons."
    )


if __name__ == "__main__":
    main()
