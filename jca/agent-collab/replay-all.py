"""Run every check in this directory: the Lean files, the Python scripts, and the drivers.

--only takes a Python regular expression and searches the names of top-level
Python checks, excluding helpers in SELF.
Top-level Lean files and refined-datatypes/replay.py require --lean.
A check skipped for a missing executable counts as a match. No match exits 1.

The Lean files are checked with `--lean`, from a Lake environment set up as the
README describes; files imported by a sibling are compiled first. Export
`PATH=$HOME/.elan/bin:$PATH` so both setup and `--lean` find `lake`, and on
macOS 27 run `lake` setup commands with `LEAN_CC=/usr/bin/clang` and
`LIBRARY_PATH` pointing to the Lean 4.19.0 toolchain's `lib` and `lib/lean`
directories so `dyld` loads the linked cache tool. The Python scripts that take
no executable run without arguments. Before running any Python check, this
script checks that the modules from `requirements.txt` (`z3`, `sympy`, `mpmath`)
import under the active interpreter and exits naming any missing module when
they do not. Replay subprocesses run with Python assertions enabled regardless
of the caller's PYTHONOPTIMIZE setting. The drivers that take an InvarGenT
executable, those that call `replay_support.guard`, run against `--compiler`
with JCA_COMPILER_REVISION set to `--revision`. A driver whose note describes
another revision reports each program whose behaviour differs, with its time,
and passes; one whose note describes this revision fails on the first changed
expectation, as recorded.

With `--numeric-driver`, the three named scripts thesis-review-41.py,
thesis-review-43.py and thesis-review-44.py receive that executable as
`--driver`. Build the current oracle with `dune build src/NativeOracle.exe`.
Earlier-revision compilers, trace drivers, mutants, and the patched drivers
for Reviews 4, 7, 20 and 61 require the direct commands in their notes.

Exits 0 when every check passes, 1 on failure and 2 on usage errors,
including an --only expression that Python cannot compile.
SIGTERM stops the active check before terminating the runner. Cleanup
covers its process group and descendant groups still visible under it
in the process tree, including children that started a new session.
"""
import replay_support
if __name__ == "__main__":
    # Self-tests that need no newer interpreter import this file for its tables.
    replay_support.require_python(__file__, *replay_support.REPLAY_ALL_PYTHON)
import argparse
import ast
import io
import json
import os
from pathlib import Path
import re
import selectors
import shlex
import shutil
import signal
import subprocess
import sys
from tempfile import TemporaryDirectory
import time

from replay_instrumented import kill_process_tree, validate_executable_file

HERE = Path(__file__).resolve().parent
SELF = {
    "replay-all.py",
    "replay_support.py",
    "replay_controls.py",
    "replay_instrumented.py",
    "replay_test_support.py",
}
# Scripts whose only mode takes an executable this replay does not build.
NEEDS_PATCHED_EXECUTABLE = {
    "thesis-review-4.py": "the checker built from the driver it prints",
    "thesis-review-7.py": "the pruning driver built from thesis-review-7-pruning.ml",
    "thesis-review-20-audit.py": "the probe built from the review 20 audit patch",
    "thesis-review-61-oracle.py": "a checker built from the driver it prints",
}
COMPILER_NAMES = {"invargent", "compiler", "solver"}
NUMERIC_DRIVER_SCRIPTS = {
    "thesis-review-41.py", "thesis-review-43.py", "thesis-review-44.py",
}
# Drivers whose compiler argument is optional to argparse but that refuse to
# run without an executable.
NEEDS_SOME_EXECUTABLE = {"thesis-review-38.py", "thesis-review-39.py",
                         "thesis-review-40.py", "thesis-review-61.py"}
DEFAULT_VENV = Path("~/.venvs/invargent-jca")
# Modules installed by requirements.txt: (import_name, requirement_name).
REQUIRED_MODULES = (
    ("z3", "z3-solver"),
    ("sympy", "sympy"),
    ("mpmath", "mpmath"),
)


def driver_contract(path):
    """The guard's keywords, and whether the driver can run without the compiler.

    None when the script calls no guard."""
    guard = replay_support.guard_keywords(path)
    if guard is None:
        return None
    tree = ast.parse(path.read_text(encoding="utf-8"))
    required = None
    for node in ast.walk(tree):
        if not isinstance(node, ast.Call) or not isinstance(node.func, ast.Attribute):
            continue
        if node.func.attr == "add_argument" and node.args:
            first = node.args[0]
            if not isinstance(first, ast.Constant):
                continue
            keywords = {k.arg: k.value for k in node.keywords}
            if first.value in COMPILER_NAMES:
                required = "nargs" not in keywords
            elif first.value == "--compiler":
                flag = keywords.get("required")
                required = isinstance(flag, ast.Constant) and flag.value is True
    guard["required"] = bool(required) or path.name in NEEDS_SOME_EXECUTABLE
    return guard


def lean_order(files, wanted):
    """The wanted files, each after the siblings it imports, which are included."""
    names = {f.stem: f for f in files}
    imports = {f.stem: re.findall(r"^import\s+«?([\w.-]+?)»?\s*$", f.read_text(encoding="utf-8"), re.M)
               for f in files}
    order, seen = [], set()
    def visit(name):
        if name in seen:
            return
        seen.add(name)
        for dependency in imports[name]:
            if dependency in names:
                visit(dependency)
        order.append(names[name])
    for name in sorted(names):
        if wanted(names[name].name):
            visit(name)
    return order


class Terminated(BaseException):
    """Unwind the replay's temporary directories before restoring signal death."""


def collect_output(process, deadline, terminated, data):
    """Read to EOF and observe exit without reaping the session leader."""
    with selectors.DefaultSelector() as pipes:
        pipes.register(process.stdout, selectors.EVENT_READ)
        while not terminated():
            remaining = deadline - time.monotonic()
            if remaining <= 0:
                return False
            if pipes.get_map():
                # Python retries interrupted reads. Bound the delay before
                # checking for SIGTERM even when the driver is silent.
                if pipes.select(min(0.25, remaining)):
                    chunk = os.read(process.stdout.fileno(), 65536)
                    if chunk:
                        data.write(chunk)
                    else:
                        pipes.unregister(process.stdout)
            elif os.waitid(os.P_PID, process.pid, os.WEXITED | os.WNOHANG | os.WNOWAIT):
                return True
            else:
                # A check can close stdout before it exits.
                time.sleep(min(0.01, remaining))
    return False


def run_check(command, cwd, env, timeout):
    """Return merged output and the exit code. A per-check timeout has code None."""
    terminated = False

    def on_term(signum, frame):
        # Raising here could lose the child during Popen or interrupt cleanup.
        nonlocal terminated
        terminated = True

    data = io.BytesIO()
    previous = signal.signal(signal.SIGTERM, on_term)
    try:
        with subprocess.Popen(command, cwd=cwd, env=env, text=True, start_new_session=True,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT) as process:
            completed = False
            try:
                deadline = time.monotonic() + timeout
                completed = collect_output(process, deadline, lambda: terminated, data)
            finally:
                # The unreaped leader still reserves the group ID if it exited
                # just as SIGTERM arrived and a child redirected its output.
                if terminated or not completed:
                    kill_process_tree(process.pid)
            if not completed and not terminated:
                collect_output(process, float("inf"), lambda: terminated, data)
    finally:
        signal.signal(signal.SIGTERM, previous)
        if terminated:
            raise Terminated
    data.seek(0)
    with io.TextIOWrapper(data, encoding=process.stdout.encoding) as text:
        return text.read(), process.returncode if completed else None


class Run:
    def __init__(self, logs, timeout):
        self.logs = logs
        self.timeout = timeout
        self.failures = []

    def __call__(self, label, command, *, cwd=HERE, env=None, ok=lambda out: True):
        start = time.monotonic()
        output, returncode = run_check(command, cwd, env, self.timeout)
        if returncode is None:
            passed, status = False, f"FAIL (no result within {self.timeout} s)"
        else:
            passed = returncode == 0 and ok(output)
            status = "ok" if passed else f"FAIL (exit {returncode})"
        seconds = time.monotonic() - start
        lines = output.splitlines()
        summary = [line for line in lines if line.startswith("replay:")]
        print(f"{status:24} {seconds:8.1f} s  {label}", flush=True)
        # A driver's per-program report starts at its "Behaviour of" line. Without
        # a log to keep it, it is printed here, so no difference goes unnamed.
        report = [i for i, line in enumerate(lines) if line.startswith("Behaviour of ")]
        shown = lines[report[-1]:] if report and not self.logs else summary
        for line in shown:
            print(f"{'':36}{line}", flush=True)
        if self.logs:
            self.logs.mkdir(parents=True, exist_ok=True)
            (self.logs / (label.replace("/", "_") + ".log")).write_text(output, encoding="utf-8")
        if not passed:
            self.failures.append(label)
            if not summary:
                for line in output.splitlines()[-15:]:
                    print(f"{'':36}{line}", flush=True)
        return passed


def check_lean(run, compiler, files, nested_python, env):
    lake = shutil.which("lake")
    if not lake:
        sys.exit("--lean needs `lake` on PATH (see the README).")
    base = subprocess.run([lake, "env", "printenv", "LEAN_PATH"], cwd=HERE, text=True,
                          capture_output=True, check=True).stdout.strip()
    lean = subprocess.run([lake, "env", "which", "lean"], cwd=HERE, text=True,
                          capture_output=True, check=True).stdout.strip()
    build = HERE / ".lake" / "notes"
    build.mkdir(parents=True, exist_ok=True)
    def clean(output):
        return "declaration uses 'sorry'" not in output
    for file in files:
        run(file.name, [lean, "-o", str(build / (file.stem + ".olean")), file.name],
            env=dict(env, LEAN_PATH=os.pathsep.join([str(build), base])), ok=clean)
    # The refined-datatypes generator checks its own two Lean files, and with a
    # compiler, unique.gadt under the same replay guard as the drivers.
    if nested_python:
        command = [sys.executable, "replay.py", "--lean", lean]
        if compiler:
            command += ["--compiler", str(compiler)]
        run("refined-datatypes/replay.py", command, cwd=HERE / "refined-datatypes",
            env=dict(env, LEAN_PATH=base))


def executable_option(parser, option, path):
    """The resolved path of an executable named by `option`, or a usage error.

    `validate_executable_file` resolves strictly: a lenient resolve would let
    `missing/../invargent` name `./invargent`, which the shell would refuse. A
    symlink loop raises OSError, or RuntimeError before Python 3.13.
    """
    if path is None:
        return None
    try:
        return validate_executable_file(path)
    except FileNotFoundError:
        parser.error(f"{option} does not exist: {path}")
    except (OSError, RuntimeError) as exc:
        parser.error(f"{option} cannot be resolved: {exc}")
    except ValueError as exc:
        parser.error(f"{option} is {exc}")


def main():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--compiler", type=Path, help="InvarGenT executable for the drivers")
    parser.add_argument("--numeric-driver", type=Path,
                        help="NativeOracle.exe for the numeric queries in reviews 41, 43 and 44")
    parser.add_argument("--revision", help="its revision (default: this checkout's HEAD)")
    parser.add_argument("--lean", action="store_true", help="also check the Lean files")
    parser.add_argument("--only", help="run only the checks whose file name matches this regex")
    parser.add_argument("--timeout", type=replay_support.positive_timeout, default=7200,
                        help="seconds per check (default 7200; raise for drivers running many programs under a large --check-timeout)")
    parser.add_argument("--logs", type=Path, help="write each check's output to this directory")
    parser.add_argument("--save-programs", type=Path,
                        help="copy each program a driver compiles to this directory")
    parser.add_argument(
        "--check-timeout", type=int, metavar="MS",
        help="pass -check_timeout MS to every compiler run (10000 by default) "
             "and export JCA_CHECK_TIMEOUT_MS so drivers can scale their subprocess caps",
    )
    args = parser.parse_args()
    if args.check_timeout is not None and args.check_timeout < 0:
        parser.error("--check-timeout must be non-negative")
    numeric_driver = executable_option(parser, "--numeric-driver", args.numeric_driver)
    compiler = executable_option(parser, "--compiler", args.compiler)
    run = Run(args.logs.resolve() if args.logs else None, args.timeout)
    try:
        selected = re.compile(args.only) if args.only is not None else None
    except (re.error, OverflowError, ValueError, RecursionError) as exc:
        # Huge repeat counts and deep nesting can hit Python's limits before re reports a syntax error.
        parser.error(f"invalid --only regex: {exc}")

    def wanted(name):
        return selected is None or selected.search(name)

    revision = args.revision
    if compiler and not revision:
        revision = subprocess.run(["git", "rev-parse", "HEAD"], cwd=HERE, text=True,
                                  capture_output=True, check=True).stdout.strip()
    compiler_display = compiler

    env = dict(os.environ)
    env.pop("PYTHONOPTIMIZE", None)
    env.pop("JCA_COMPILER_REVISION", None)
    env.pop("JCA_SAVE_PROGRAMS", None)
    env.pop("JCA_CHECK_TIMEOUT_MS", None)
    env.pop(replay_support.COMPILER_TIMEOUT_VARIABLE, None)
    env.pop(replay_support.COMPILER_TIMEOUT_ACK_VARIABLE, None)
    if revision:
        env["JCA_COMPILER_REVISION"] = revision
    if args.save_programs:
        env["JCA_SAVE_PROGRAMS"] = str(args.save_programs.resolve())
    with TemporaryDirectory() as tmp:
        if compiler and args.check_timeout is not None:
            # The drivers spell out the compiler's options, so a wrapper adds this one.
            wrapper = Path(tmp) / compiler.name
            wrapper.write_text(f'#!/bin/sh\nexec "{compiler}" -check_timeout {args.check_timeout} "$@"\n')
            wrapper.chmod(0o755)
            compiler = wrapper
            env["JCA_CHECK_TIMEOUT_MS"] = str(args.check_timeout)
        replay(args, run, compiler, wanted, env, compiler_display=compiler_display,
               revision=revision, numeric_driver=numeric_driver)


_IMPORT_PROBE = """
import importlib, json, sys
out = sys.stdout
sys.stdout = sys.stderr
missing = []
broken = []
for module, package in json.loads(sys.argv[1]):
    try:
        importlib.import_module(module)
    except ModuleNotFoundError as error:
        if error.name == module:
            missing.append(f"{module} ({package})" if package != module else module)
        else:
            broken.append(f"{module} ({type(error).__name__}: {error})")
    except Exception as error:
        broken.append(f"{module} ({type(error).__name__}: {error})")
out.write(json.dumps({"missing": missing, "broken": broken}))
"""


def check_python_imports(env):
    """Verify the packages from requirements.txt import under sys.executable in HERE."""
    probe = subprocess.run(
        [sys.executable, "-c", _IMPORT_PROBE, json.dumps(REQUIRED_MODULES)],
        cwd=HERE, env=env, text=True, capture_output=True,
    )
    if probe.returncode != 0:
        detail = (probe.stderr or probe.stdout).strip()
        sys.exit(f"Failed to probe Python imports for {sys.executable} (exit {probe.returncode}): {detail}")
    result = json.loads(probe.stdout)
    missing, broken = result["missing"], result["broken"]
    if not missing and not broken:
        return
    lines = []
    if missing:
        lines.append(f"Missing Python module(s) for {sys.executable}: {', '.join(missing)}.")
    if broken:
        lines.append(f"Failed to import Python module(s) for {sys.executable}: {', '.join(broken)}.")
    requirements = shlex.quote(str(HERE / "requirements.txt"))
    lines.append(
        f"Run with a Python environment built from requirements.txt "
        f"(on fleet boxes: {DEFAULT_VENV}/bin/python3), or create one:\n"
        f"  python3 -m venv {DEFAULT_VENV} && "
        f"{DEFAULT_VENV}/bin/pip install -r {requirements}"
    )
    sys.exit("\n".join(lines))


def plan_python_checks(compiler, wanted, *, numeric_driver=None):
    """Collect the runnable Python checks and those skipped for missing inputs."""
    planned = []
    skipped = []
    for script in sorted(HERE.glob("*.py")):
        name = script.name
        if name in SELF or not wanted(name):
            continue
        if name in NEEDS_PATCHED_EXECUTABLE:
            skipped.append(f"{name} (needs {NEEDS_PATCHED_EXECUTABLE[name]})")
            continue
        contract = driver_contract(script)
        command = [sys.executable, name]
        if contract and compiler:
            command += [str(compiler)] if contract["compiler"] == "positional" else [
                contract["compiler"], str(compiler)]
            command += list(contract.get("options", ()))
        elif contract and contract["required"]:
            skipped.append(f"{name} (needs --compiler)")
            continue
        if numeric_driver and name in NUMERIC_DRIVER_SCRIPTS:
            command += ["--driver", str(numeric_driver)]
        planned.append((name, command))
    return planned, skipped


def replay(args, run, compiler, wanted, env, *, compiler_display=None, revision=None,
           numeric_driver=None):
    planned, skipped = plan_python_checks(compiler, wanted, numeric_driver=numeric_driver)
    lean_files = lean_order(sorted(HERE.glob("*.lean")), wanted) if args.lean else []
    matches_nested = wanted("refined-datatypes/replay.py")
    nested_python = args.lean and matches_nested
    if args.only is not None and not (planned or skipped or lean_files or nested_python):
        message = f"--only matched no checks: {args.only}"
        if not args.lean and (matches_nested or any(wanted(f.name) for f in HERE.glob("*.lean"))):
            message += "\nLean files and refined-datatypes/replay.py require --lean."
        sys.exit(message)
    if any(name == "replay_instrumented_test.py" for name, _ in planned):
        # Before the import probe, whose missing packages would hide the interpreter.
        replay_support.require_python("replay_instrumented_test.py",
                                      *replay_support.INSTRUMENTED_TEST_PYTHON)
    if planned or nested_python:
        check_python_imports(env)
    if compiler_display:
        print(f"Drivers run against {compiler_display} as revision {revision}.", flush=True)
    if args.lean:
        check_lean(run, compiler, lean_files, nested_python, env)
    for name, command in planned:
        run(name, command, env=env)

    for line in skipped:
        print(f"{'skipped':24} {'':10}  {line}")
    print(f"{len(run.failures)} checks failed" + (": " + ", ".join(run.failures) if run.failures else "."))
    sys.exit(1 if run.failures else 0)


if __name__ == "__main__":
    try:
        main()
    except Terminated:
        signal.signal(signal.SIGTERM, signal.SIG_DFL)
        signal.raise_signal(signal.SIGTERM)
