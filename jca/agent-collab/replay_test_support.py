"""Shared helpers for the JCA replay self-tests: a test runner and subprocess leak checks.

Every Python child launched through this module runs with `-B` and with
`error::ResourceWarning` merged at the end of `PYTHONWARNINGS` (without
mutating the caller's environment mapping). Captured text stderr is then
checked for any line starting with `ResourceWarning: unclosed file `, which
a file finalizer emits without changing the child's exit status. Other stderr
text and non-zero exit codes pass through unchanged to the caller.

The runner (`find_tests`, `choose_tests`, `run_tests`) calls a file's top-level `test_*`
functions and requires each call to return None. It does not detect a decorator that swallows
the call, a test that returns early, or a `test_*` function defined inside another function or
a class.
"""
import argparse
import ast
import fcntl
import inspect
import os
from pathlib import Path
import signal
import subprocess
import sys
import time

RESOURCE_WARNING_FILTER = "error::ResourceWarning"
UNCLOSED_FILE_PREFIX = "ResourceWarning: unclosed file "


def find_tests(module):
    """Return the top-level test_* functions of a module by name, in file order.

    `module` is the module's `globals()`. The names are read from the source, because
    a second definition of a name replaces the first in the module without a trace.
    Refuses a test_* name of the module that is not a top-level function.
    """
    tests = {}
    for node in ast.parse(Path(module["__file__"]).read_text(encoding="utf-8")).body:
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)) and node.name.startswith("test_"):
            assert node.name not in tests, f"{node.name} is defined twice"
            tests[node.name] = module[node.name]
    missed = [name for name in module if name.startswith("test_") and name not in tests]
    assert not missed, f"not a top-level function: {', '.join(missed)}"
    return tests


def choose_tests(tests, description):
    """Return the test names on the command line; exit with status 2 on an unknown one."""
    parser = argparse.ArgumentParser(description=description, epilog="tests: " + ", ".join(tests))
    parser.add_argument("tests", nargs="*", metavar="test", help="run only this test (default: all)")
    chosen = parser.parse_args().tests
    unknown = [name for name in chosen if name not in tests]
    if unknown:
        parser.error(f"unknown test: {', '.join(unknown)} (known: {', '.join(tests)})")
    return chosen


def run_tests(tests, chosen, setup, summary):
    """Call the chosen tests, or all when none is chosen, then print what ran.

    `setup` maps parameter names of the tests to values. `summary` is printed after a full run.
    """
    for name, test in tests.items():
        if not chosen or name in chosen:
            result = test(*(setup[parameter] for parameter in inspect.signature(test).parameters))
            # Calling a generator or an async function returns an object and runs none of its body.
            assert result is None, f"{name} returned {result!r}, not None"
    if chosen:
        print("Ran only the chosen tests: " + ", ".join(name for name in tests if name in chosen))
    else:
        print(summary)


def resource_warning_env(env=None):
    """Return a copy of env with error::ResourceWarning appended to PYTHONWARNINGS."""
    child_env = dict(os.environ if env is None else env)
    warning_parts = [p for p in child_env.get("PYTHONWARNINGS", "").split(",") if p]
    if not warning_parts or warning_parts[-1] != RESOURCE_WARNING_FILTER:
        warning_parts.append(RESOURCE_WARNING_FILTER)
    child_env["PYTHONWARNINGS"] = ",".join(warning_parts)
    return child_env


def python_command(args):
    """Build a `[sys.executable, "-B", ...]` argv list from stringified args."""
    return [sys.executable, "-B", *(str(arg) for arg in args)]


def assert_no_unclosed_file_warning(stderr, *, label="child"):
    """Fail if captured stderr contains a ResourceWarning line for an unclosed file."""
    if stderr is None:
        raise AssertionError(f"{label} stderr was not captured")
    for line in stderr.splitlines():
        if line.startswith(UNCLOSED_FILE_PREFIX):
            raise AssertionError(f"{label} leaked an open file: {line}\n{stderr}")


def run_python(args, *, cwd=None, env=None, timeout=None, label="child"):
    """Run a Python child with ResourceWarning enabled and fail on unclosed-file lines."""
    proc = subprocess.run(
        python_command(args),
        cwd=cwd,
        env=resource_warning_env(env),
        text=True,
        capture_output=True,
        timeout=timeout,
    )
    assert_no_unclosed_file_warning(proc.stderr, label=label)
    return proc


def popen_python(args, *, cwd=None, env=None, start_new_session=False, pass_fds=()):
    """Launch a Python child with -B, ResourceWarning enabled, and captured text pipes."""
    return subprocess.Popen(
        python_command(args),
        cwd=cwd,
        env=resource_warning_env(env),
        text=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        start_new_session=start_new_session,
        pass_fds=pass_fds,
    )


def finish_popen(proc, *, timeout=None, label="child"):
    """Collect a Popen child's stdio, check stderr for unclosed-file warnings, and return (stdout, stderr)."""
    stdout, stderr = proc.communicate(timeout=timeout)
    assert_no_unclosed_file_warning(stderr, label=label)
    return stdout, stderr


def cleanup_popen(proc, *, kill_group=False, timeout=5.0):
    """Terminate an unfinished Popen child (or its process group) and close its stdio pipes."""
    if proc is None:
        return
    try:
        if proc.poll() is None:
            if kill_group:
                try:
                    os.killpg(proc.pid, signal.SIGKILL)
                except ProcessLookupError:
                    pass
            else:
                proc.kill()
            proc.wait(timeout=timeout)
    finally:
        for stream in (proc.stdout, proc.stderr):
            if stream is not None:
                stream.close()


def wait_for_file(path, timeout=10.0):
    deadline = time.monotonic() + timeout
    while time.monotonic() < deadline:
        if path.is_file():
            return
        time.sleep(0.02)
    raise AssertionError(f"timed out waiting for {path}")


def is_lock_held(lock_path):
    fd = os.open(lock_path, os.O_CREAT | os.O_RDWR, 0o644)
    try:
        try:
            fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            return True
        fcntl.flock(fd, fcntl.LOCK_UN)
        return False
    finally:
        os.close(fd)


def wait_for_lock_release(lock_path, timeout=5.0):
    deadline = time.monotonic() + timeout
    while time.monotonic() < deadline:
        if not is_lock_held(lock_path):
            return
        time.sleep(0.02)
    raise AssertionError(f"detached process still holds {lock_path} after timeout/kill")
