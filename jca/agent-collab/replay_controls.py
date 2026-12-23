"""Run a JCA replay driver under an injected compiler failure and observe its side effects.

This harness replaces the ad-hoc scratch wrappers rebuilt in #419 and #443. It wraps
an InvarGenT executable, logs Python writes to `.ml` files through a `sitecustomize`
audit hook, counts `ocaml` runs through a PATH shim, and can compare the current
worktree against a git base revision extracted with `git archive` in one command.

The driver's supervisor sends its diagnostics to the caller's stderr. JSON
includes driver stdout and stderr only with `--show-output`. The driver
controls the streams of its own subprocesses.

OCaml attribution follows direct Python subprocess argv launches in the same thread.
A script probe (`ocaml [-noinit] FILE.ml`) or a stdin probe inside
`replay_support.probe_source(FILE.ml)` matches the latest compile attempt on that thread
for that output path (`attribution="output-path"`), even if the compile failed or an
injection removed the output. An undeclared stdin probe records the thread's latest
compile attempt as a hint (`attribution="latest-compile"`). Probes with no matching
compile attempt on the thread stay unattributed (`attribution=None`). It leaves stdin
contents, shell calls, and alternate compilers untracked.

Modes (`--mode`):
- `none`: observe compiles, `ocaml` runs, and writable `.ml` opens without injecting.
- `reject`: refuse the targeted compile before invoking the real compiler.
- `export`: run the real compiler, move `<source>.ml` aside to `<source>.ml.failed`
  (keeping `<source>.gadti`), and exit non-zero, matching a failed `ocamlc` check.
- `tamper`: run the real compiler and append an OCaml exit line to `<source>.ml`
  (`Sys.argv.(0) = "-stdin"` by default, or unconditional with `--tamper-on always`).
- `stall`: run the real compiler so outputs are written, then block until killed by
  the driver's subprocess timeout (optionally capped via `--stall-timeout`).
- `drop`: run the real compiler, remove `<source>.ml` (keeping `<source>.gadti`), and
  exit 0.

Targeting (`--program`, repeatable `--option`, `--occurrence`):
- `--program` matches the `.gadt` stem (or filename when ending in `.gadt`).
- `--option` matches exact tokens in the driver's compiler argv (excluding the `.gadt`
  path and any `-check_timeout` added by `--check-timeout`).
- `--occurrence` selects the 1-based match among compiles satisfying `--program` and
  all `--option` filters, or `all`.
- Fail-closed: if `--mode` is not `none` and the target matches zero compiles, or if
  `export`, `tamper`, or `drop` hits a compile that failed, passed `-no_ml`, or wrote no
  `.ml`, the harness reports the failure and exits non-zero.

Report-parser boundary (`parse_report`):
- Reads only the report-mode section emitted by `replay_support._Replay.report`, from
  the last `Behaviour of ` line through the first following `replay:` summary line.
- Recognises program rows (`  same|differs <secs> s  <label>`), 12-space-indented
  `then left unfinished: ...` rows, and other 12-space-indented difference rows.
- Ignores all other stdout/stderr text (driver prints, strict-mode output, traces).

Report check (`--expect-differs`, any injecting mode in report mode):
- Without it, the exit status says only whether the injection took effect.
- With it, each run also fails (exit 1) unless every injected compile has a `differs` row
  under its own label, the program and its driver options. `--compare-base` checks both runs.
- It does not read the reason under a row, reject further `differs` rows, or tell apart
  compiles with equal labels. A program that differs without the injection satisfies it.

Exit status of a completed run: 0 without errors, 2 when an injection matched no compile or did
not take effect, and 1 for any other error (a timeout, a failed launch, a missing `differs` row,
or, in report mode, a failing driver). An injected compile whose compiler does not start is a
failed launch. The kind recorded with each error decides, never its text.
"""
import argparse
from collections import Counter
from dataclasses import dataclass
import fcntl
import io
import json
import math
import os
from pathlib import Path
import re
import resource
import selectors
import shlex
import shutil
import signal
import subprocess
import sys
import tarfile
import tempfile
from tempfile import TemporaryDirectory
import time

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))
import replay_support
from replay_instrumented import validate_executable_file

MODES = ("none", "reject", "export", "tamper", "stall", "drop")
TAMPER_ON = ("stdin", "always")

_PROGRAM_ROW_RE = re.compile(r"^  (same|differs)\s+([0-9]+(?:\.[0-9]+)?) s  (.*)$")
_UNFINISHED_PREFIX = "            then left unfinished: "
_DETAIL_PREFIX = "            "

_SITECUSTOMIZE_SOURCE = '''"""Observe the replay driver's writes and compile/probe launches."""
import importlib.machinery
import importlib.util
import json
import os
import subprocess
import sys
import threading
import uuid

_AUDIT_DIR = os.path.realpath(os.path.dirname(__file__))
_LOG_PATH = os.environ.get("JCA_CONTROL_AUDIT_LOG")
_COMPILER_WRAPPER = os.environ.get("JCA_CONTROL_COMPILER_WRAPPER")
_COMPILE_TOKEN = "JCA_CONTROL_COMPILE_TOKEN"
_PREVIOUS_TOKEN = "JCA_CONTROL_PREVIOUS_TOKEN"
_PROBE_SOURCE = "JCA_CONTROL_PROBE_SOURCE"
_launch = threading.local()
_WRITE_FLAGS = (
    getattr(os, "O_WRONLY", 0)
    | getattr(os, "O_RDWR", 0)
    | getattr(os, "O_APPEND", 0)
    | getattr(os, "O_CREAT", 0)
    | getattr(os, "O_TRUNC", 0)
)


def _path_str(raw):
    if isinstance(raw, (str, bytes, os.PathLike)):
        return os.fsdecode(os.fspath(raw))
    return None


def _write_record(record):
    if not _LOG_PATH:
        return
    payload = (json.dumps(record, sort_keys=True) + "\\n").encode("utf-8")
    fd = os.open(_LOG_PATH, os.O_WRONLY | os.O_CREAT | os.O_APPEND, 0o644)
    try:
        os.write(fd, payload)
    finally:
        os.close(fd)


def _audit(event, args):
    if not _LOG_PATH:
        return
    if event == "open" and len(args) >= 3:
        path = _path_str(args[0])
        if path is None or not path.endswith(".ml") or path == _LOG_PATH:
            return
        mode, flags = args[1], args[2]
        if mode is not None:
            writable = any(ch in mode for ch in ("w", "a", "x", "+"))
        else:
            writable = isinstance(flags, int) and bool(flags & _WRITE_FLAGS)
        if writable:
            _write_record({
                "event": "open",
                "path": path,
                "filename": os.path.basename(path),
                "mode": mode,
                "flags": flags,
                "pid": os.getpid(),
            })
    elif event == "os.rename" and len(args) >= 2:
        dst = _path_str(args[1])
        if dst is not None and dst.endswith(".ml") and dst != _LOG_PATH:
            _write_record({
                "event": "os.rename",
                "path": dst,
                "filename": os.path.basename(dst),
                "mode": None,
                "flags": None,
                "pid": os.getpid(),
            })
    elif event == "os.truncate" and len(args) >= 1:
        path = _path_str(args[0])
        if path is not None and path.endswith(".ml") and path != _LOG_PATH:
            _write_record({
                "event": "os.truncate",
                "path": path,
                "filename": os.path.basename(path),
                "mode": None,
                "flags": None,
                "pid": os.getpid(),
            })


class _TrackedPopen(subprocess.Popen):
    def __init__(self, args, bufsize=-1, executable=None, stdin=None, stdout=None,
                 stderr=None, preexec_fn=None, close_fds=True, shell=False, cwd=None,
                 env=None, *rest, **kwargs):
        argv = args if isinstance(args, (tuple, list)) else ()
        command = (_path_str(argv[0]) or "") if argv else ""
        direct = not shell and executable is None
        previous = getattr(_launch, "compile_token", "")
        token = ""
        if os.path.basename(command) == "ocaml":
            if direct:
                env = dict(os.environ if env is None else env)
                env[_COMPILE_TOKEN] = previous
                replay_mod = sys.modules.get("replay_support")
                getter = getattr(replay_mod, "current_probe_source", None)
                declared = getter() if callable(getter) else None
                if declared is not None:
                    workdir = _path_str(cwd) or os.getcwd()
                    env[_PROBE_SOURCE] = os.path.realpath(os.path.join(workdir, declared))
                else:
                    env.pop(_PROBE_SOURCE, None)
        elif any((_path_str(arg) or "").endswith(".gadt") for arg in argv[1:]):
            _launch.compile_token = ""
            workdir = _path_str(cwd) or os.getcwd()
            if direct and os.path.realpath(os.path.join(workdir, command)) == _COMPILER_WRAPPER:
                token = uuid.uuid4().hex
                env = dict(os.environ if env is None else env)
                env.pop(_PROBE_SOURCE, None)
                env.update({_COMPILE_TOKEN: token, _PREVIOUS_TOKEN: previous})
        super().__init__(args, bufsize, executable, stdin, stdout, stderr, preexec_fn,
                         close_fds, shell, cwd, env, *rest, **kwargs)
        if token:
            _launch.compile_token = token


if _LOG_PATH:
    sys.addaudithook(_audit)
    subprocess.Popen = _TrackedPopen

# Chain to any downstream sitecustomize so the host environment's own hook still runs.
_downstream = [p for p in sys.path if os.path.realpath(p) != _AUDIT_DIR]
_spec = importlib.machinery.PathFinder.find_spec("sitecustomize", _downstream)
if _spec is not None and _spec.loader is not None:
    _mod = importlib.util.module_from_spec(_spec)
    _spec.loader.exec_module(_mod)
'''


@dataclass(frozen=True)
class Target:
    program: str = None
    options: tuple = ()
    occurrence: object = 1

    def to_dict(self):
        return {
            "program": self.program,
            "options": list(self.options),
            "occurrence": self.occurrence,
        }


@dataclass(frozen=True)
class ControlError:
    kind: str  # "timeout", "launch", "driver", "injection" or "report"
    message: str


@dataclass
class ControlResult:
    label: str
    driver: str
    compiler: str
    mode: str
    target: dict
    revision: object
    returncode: object
    timed_out: bool
    seconds: float
    compiles: list
    injected: list
    ocaml_runs: list
    ml_writes: list
    report: object
    errors: list
    stdout: str
    stderr: str
    stall_timeout: object = None

    def to_dict(self, *, include_output=False):
        data = {
            "label": self.label,
            "driver": self.driver,
            "compiler": self.compiler,
            "mode": self.mode,
            "stall_timeout": self.stall_timeout,
            "target": self.target,
            "revision": self.revision,
            "returncode": self.returncode,
            "timed_out": self.timed_out,
            "seconds": round(self.seconds, 3),
            "compiles": self.compiles,
            "injected": self.injected,
            "ocaml_runs": self.ocaml_runs,
            "ml_writes": self.ml_writes,
            "report": self.report,
            "errors": [e.message for e in self.errors],
        }
        if include_output:
            data["stdout"] = self.stdout
            data["stderr"] = self.stderr
        return data


def _exit_with_signed_returncode(returncode):
    """Preserve signal death as a signal rather than collapsing it to 128 + sig."""
    if returncode < 0:
        sig = -returncode
        try:
            resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
        except (OSError, ValueError):
            pass
        if sig != signal.SIGKILL:
            try:
                signal.signal(sig, signal.SIG_DFL)
            except (OSError, ValueError):
                pass
        os.kill(os.getpid(), sig)
        os._exit(128 + sig)
    sys.exit(returncode)


def _append_jsonl(path, record):
    with open(path, "a", encoding="utf-8") as handle:
        handle.write(json.dumps(record, sort_keys=True) + "\n")
        handle.flush()


def _read_jsonl(path):
    if not path.exists():
        return []
    records = []
    for line in path.read_text(encoding="utf-8").splitlines():
        line = line.strip()
        if line:
            records.append(json.loads(line))
    return records


def _file_stat(path):
    try:
        st = path.stat()
    except OSError:
        return None
    return (st.st_dev, st.st_ino, st.st_mtime_ns, st.st_ctime_ns, st.st_size)


def _read_status_file(status_path):
    try:
        return Path(status_path).read_bytes()
    except OSError:
        return b""


def _unlink_quiet(path):
    if path is None:
        return
    try:
        Path(path).unlink()
    except OSError:
        pass


def _decode_supervisor_status(raw, fallback_rc):
    """Decode supervisor status JSON into (signed_returncode, error_message).

    Never substitutes the supervisor's own exit code as a child returncode: an empty
    or invalid payload is reported as a supervision error with returncode=None.
    """
    if not raw:
        return None, f"supervisor exited without reporting child status (supervisor rc={fallback_rc})"
    try:
        payload = json.loads(raw.decode("utf-8"))
    except (UnicodeDecodeError, json.JSONDecodeError) as err:
        return None, f"supervisor reported malformed status (supervisor rc={fallback_rc}): {err}"
    if isinstance(payload, dict):
        if payload.get("kind") == "exit":
            return payload.get("returncode"), None
        if payload.get("kind") == "launch_error":
            return None, payload.get("message") or "failed to launch child"
    return None, f"supervisor reported unexpected status (supervisor rc={fallback_rc}): {payload!r}"


def _popen_supervised(
    cmd, *, cwd=None, env=None, text=False, stdout=None, stderr=None, status_dir=None
):
    """Launch cmd inside a supervised session that kills its process group if this parent dies.

    Returns (proc, life_w_fd, status_path). The supervisor writes the child's signed
    Popen.returncode or explicit OSError launch failure to status_path with no pipe
    buffer limit and no helper threads.
    """
    status_fd, status_path = tempfile.mkstemp(
        prefix="jca-sup-", suffix=".json", dir=str(status_dir) if status_dir is not None else None
    )
    os.close(status_fd)
    try:
        life_r, life_w = os.pipe()
    except BaseException:
        _unlink_quiet(status_path)
        raise
    os.set_inheritable(life_r, True)
    os.set_inheritable(life_w, False)
    supervisor_cmd = [
        sys.executable,
        str(Path(__file__).resolve()),
        "--_supervise",
        str(life_r),
        status_path,
    ]
    stderr_reader = stderr_w = None
    try:
        pass_fds = (life_r,)
        if stderr == subprocess.PIPE:
            # The supervisor needs the caller's stderr even during Python
            # startup. Pass the driver's pipe separately, like the life pipe.
            stderr_r, stderr_w = os.pipe()
            stderr_reader = os.fdopen(stderr_r, "r" if text else "rb")
            pass_fds += (stderr_w,)
            stderr = None
        supervisor_cmd.append("-" if stderr_w is None else str(stderr_w))
        proc = subprocess.Popen(
            [*supervisor_cmd, "--", *map(str, cmd)],
            cwd=cwd,
            env=env,
            text=text,
            stdout=stdout,
            stderr=stderr,
            start_new_session=True,
            pass_fds=pass_fds,
        )
    except BaseException:
        if stderr_reader is not None:
            stderr_reader.close()
        os.close(life_r)
        os.close(life_w)
        _unlink_quiet(status_path)
        raise
    finally:
        if stderr_w is not None:
            os.close(stderr_w)
    os.close(life_r)
    # communicate() drains both pipes together, including on timeout.
    if stderr_reader is not None:
        proc.stderr = stderr_reader
    return proc, life_w, Path(status_path)


def _run_supervisor(life_r, status_path, cmd, *, child_stderr=None):
    """Session leader: spawn cmd in this process group and report signed status or launch error.

    Uses selectors.DefaultSelector with a bounded wait and child.poll() (zero threads,
    no 1024-fd limit, independent of inherited SIGCHLD masks) and a per-invocation
    status file (no pipe buffer limit). All supervision setup runs before Popen, and
    any error after Popen kills the group.
    """
    def _write_status(payload):
        try:
            Path(status_path).write_text(json.dumps(payload, sort_keys=True), encoding="utf-8")
        except OSError:
            pass

    selector = selectors.DefaultSelector()
    try:
        selector.register(life_r, selectors.EVENT_READ)
        if selector.select(timeout=0):
            os._exit(1)

        def _on_term(_signum, _frame):
            os.killpg(os.getpgrp(), signal.SIGKILL)

        signal.signal(signal.SIGTERM, _on_term)
        # Reset an inherited SIG_IGN on SIGCHLD so the kernel does not auto-reap
        # child and turn ECHILD into a spurious exit 0 in child.poll().
        signal.signal(signal.SIGCHLD, signal.SIG_DFL)

        try:
            child = subprocess.Popen(cmd, close_fds=True, stderr=child_stderr)
        except OSError as err:
            _write_status({
                "kind": "launch_error",
                "errno": err.errno,
                "strerror": err.strerror,
                "filename": err.filename,
                "message": str(err),
            })
            os._exit(126)

        try:
            while True:
                rc = child.poll()
                if rc is not None:
                    break
                if selector.select(timeout=0.05):
                    os.killpg(os.getpgrp(), signal.SIGKILL)
        except BaseException:
            os.killpg(os.getpgrp(), signal.SIGKILL)
            raise

        _write_status({"kind": "exit", "returncode": rc})
        os._exit(0)
    finally:
        selector.close()
        try:
            os.close(life_r)
        except OSError:
            pass


def _run_child_tied_to_parent(cmd, *, status_dir=None):
    """Run cmd under a supervised session; return (signed_returncode, error_message)."""
    proc, life_w, status_path = _popen_supervised(cmd, status_dir=status_dir)

    def _on_term(signum, _frame):
        # Raise out of proc.wait() so the exception block below closes the lifetime
        # pipe, kills the group, and reaps proc once without re-entering Popen.wait().
        raise SystemExit(128 + signum)

    prev_term = None
    try:
        prev_term = signal.signal(signal.SIGTERM, _on_term)
        proc_rc = proc.wait()
        raw_status = _read_status_file(status_path)
        return _decode_supervisor_status(raw_status, proc_rc)
    except BaseException:
        try:
            os.close(life_w)
        except OSError:
            pass
        life_w = None
        try:
            os.killpg(proc.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        proc.wait()
        raise
    finally:
        if prev_term is not None:
            signal.signal(signal.SIGTERM, prev_term)
        if life_w is not None:
            try:
                os.close(life_w)
            except OSError:
                pass
        _unlink_quiet(status_path)


def _matches_program(source, wanted):
    if wanted is None:
        return True
    if wanted.endswith(".gadt"):
        return source.name == wanted
    return source.stem == wanted


def _run_wrapper(state_dir, argv):
    state_dir = Path(state_dir)
    config = json.loads((state_dir / "config.json").read_text(encoding="utf-8"))
    compiler = config["compiler"]
    token = os.environ.pop("JCA_CONTROL_COMPILE_TOKEN", "")
    previous = os.environ.pop("JCA_CONTROL_PREVIOUS_TOKEN", "")
    os.environ.pop("JCA_CONTROL_PROBE_SOURCE", None)
    source = replay_support._program_file([compiler, *argv])
    if source is None:
        try:
            os.execv(compiler, [compiler, *argv])
        except OSError as err:
            _append_jsonl(state_dir / "launch_errors.jsonl", {
                "kind": "compiler",
                "argv": list(argv),
                "error": str(err),
            })
            sys.stderr.write(f"replay_controls: failed to launch compiler {compiler}: {err}\n")
            sys.stderr.flush()
            sys.exit(126)

    driver_options = [arg for arg in argv if Path(arg) != source]
    ml_path = replay_support._ml_output_path(source, driver_options)
    target = config["target"]
    mode = config["mode"]
    program_ok = _matches_program(source, target["program"])
    options_ok = all(opt in driver_options for opt in target["options"])
    matched_filter = program_ok and options_ok

    lock_path = state_dir / "wrapper.lock"
    state_path = state_dir / "state.json"
    log_path = state_dir / "compiles.jsonl"

    with open(lock_path, "a+", encoding="utf-8") as lock_file:
        fcntl.flock(lock_file.fileno(), fcntl.LOCK_EX)
        try:
            if state_path.exists():
                state = json.loads(state_path.read_text(encoding="utf-8"))
            else:
                state = {"compile_index": 0, "by_program": {}, "match_count": 0}
            state["compile_index"] += 1
            compile_index = state["compile_index"]
            program_occ = state["by_program"].get(source.stem, 0) + 1
            state["by_program"][source.stem] = program_occ
            match_occ = None
            if matched_filter:
                state["match_count"] += 1
                match_occ = state["match_count"]
            occ = target["occurrence"]
            will_inject = (
                mode != "none"
                and matched_filter
                and (occ == "all" or match_occ == occ)
            )
            state_path.write_text(json.dumps(state), encoding="utf-8")
            _append_jsonl(log_path, {
                "kind": "start",
                "compile_index": compile_index,
                "compile_token": token,
                "previous_token": previous,
                "output_path": None if "-no_ml" in driver_options else os.path.realpath(ml_path),
                "program": source.stem,
                "filename": source.name,
                "options": driver_options,
                "program_occurrence": program_occ,
                "match_occurrence": match_occ,
                "matched_filter": matched_filter,
                "will_inject": will_inject,
                "mode": mode if will_inject else "none",
            })
        finally:
            fcntl.flock(lock_file.fileno(), fcntl.LOCK_UN)

    def record_end(**fields):
        with open(lock_path, "a+", encoding="utf-8") as lock_file:
            fcntl.flock(lock_file.fileno(), fcntl.LOCK_EX)
            try:
                _append_jsonl(log_path, {"kind": "end", "compile_index": compile_index, **fields})
            finally:
                fcntl.flock(lock_file.fileno(), fcntl.LOCK_UN)

    forwarded = list(argv)
    if config["check_timeout"] is not None:
        forwarded = ["-check_timeout", str(config["check_timeout"]), *forwarded]

    gadti_path = source.with_suffix(".gadti")
    ml_stat_before = _file_stat(ml_path)
    ml_existed_before = ml_stat_before is not None

    if not will_inject:
        rc, launch_error = _run_child_tied_to_parent([compiler, *forwarded], status_dir=state_dir)
        if launch_error is not None:
            record_end(
                injected=False,
                injected_ok=None,
                compiler_returncode=None,
                exit_code=None,
                launch_error=launch_error,
                ml_path=str(ml_path),
                ml_existed=ml_path.exists(),
                gadti_existed=gadti_path.exists(),
            )
            sys.stderr.write(f"replay_controls: failed to launch compiler {compiler}: {launch_error}\n")
            sys.stderr.flush()
            sys.exit(126)
        record_end(
            injected=False,
            injected_ok=None,
            compiler_returncode=rc,
            exit_code=rc,
            ml_path=str(ml_path),
            ml_existed=ml_path.exists(),
            gadti_existed=gadti_path.exists(),
        )
        _exit_with_signed_returncode(rc)

    if mode == "reject":
        message = config["message"] or f"injected rejection: {source.stem}"
        sys.stderr.write(message + "\n")
        sys.stderr.flush()
        record_end(
            injected=True,
            injected_ok=True,
            compiler_returncode=None,
            exit_code=config["exit_code"],
            ml_path=str(ml_path),
            ml_existed=ml_path.exists(),
            gadti_existed=gadti_path.exists(),
        )
        sys.exit(config["exit_code"])

    if mode == "stall" and config.get("stall_timeout") is not None:
        stall_timeout = config["stall_timeout"]
        raw_ack = os.environ.get(replay_support.COMPILER_TIMEOUT_ACK_VARIABLE)
        ack_ok = False
        if raw_ack is not None:
            try:
                ack_s = float(raw_ack)
            except ValueError:
                ack_s = None
            if ack_s is not None and math.isfinite(ack_s) and 0 < ack_s <= stall_timeout:
                ack_ok = True
        if not ack_ok:
            reason = (
                f"--stall-timeout {stall_timeout:g} s was not applied by "
                f"replay_support.compiler_timeout before stall "
                f"({replay_support.COMPILER_TIMEOUT_ACK_VARIABLE}={raw_ack!r})"
            )
            sys.stderr.write(f"replay_controls: {reason}\n")
            sys.stderr.flush()
            record_end(
                injected=True,
                injected_ok=False,
                reason=reason,
                compiler_returncode=None,
                exit_code=config["exit_code"],
                ml_path=str(ml_path),
                ml_existed=ml_existed_before,
                gadti_existed=gadti_path.exists(),
            )
            sys.exit(config["exit_code"])

    rc, launch_error = _run_child_tied_to_parent([compiler, *forwarded], status_dir=state_dir)
    if launch_error is not None:
        record_end(
            injected=True,
            injected_ok=False,
            reason=f"failed to launch compiler: {launch_error}",
            compiler_returncode=None,
            exit_code=None,
            launch_error=launch_error,
            ml_path=str(ml_path),
            ml_existed=ml_path.exists(),
            gadti_existed=gadti_path.exists(),
        )
        sys.stderr.write(f"replay_controls: failed to launch compiler {compiler}: {launch_error}\n")
        sys.stderr.flush()
        sys.exit(126)
    ml_stat_after = _file_stat(ml_path)
    ml_existed = ml_stat_after is not None
    gadti_existed = gadti_path.exists()
    overwrite_ml = "-overwrite_ml" in driver_options
    ml_written = ml_existed and (
        not ml_existed_before or (overwrite_ml and ml_stat_after != ml_stat_before)
    )

    if mode == "stall":
        do_sig = "-no_sig" not in driver_options
        do_ml = "-no_ml" not in driver_options
        expect_ml = do_ml and (overwrite_ml or not ml_existed_before)
        if rc != 0:
            record_end(
                injected=True,
                injected_ok=False,
                reason=f"compiler exited with {rc} before stall could reach post-export state",
                compiler_returncode=rc,
                exit_code=rc,
                ml_path=str(ml_path),
                ml_existed=ml_existed,
                gadti_existed=gadti_existed,
            )
            _exit_with_signed_returncode(rc)
        if do_sig and not gadti_existed:
            record_end(
                injected=True,
                injected_ok=False,
                reason=f"compiler produced no .gadti file ({gadti_path.name}) before stall",
                compiler_returncode=0,
                exit_code=0,
                ml_path=str(ml_path),
                ml_existed=ml_existed,
                gadti_existed=False,
            )
            sys.exit(0)
        if expect_ml and not ml_written:
            record_end(
                injected=True,
                injected_ok=False,
                reason=f"compiler did not write {ml_path.name} before stall",
                compiler_returncode=0,
                exit_code=0,
                ml_path=str(ml_path),
                ml_existed=ml_existed,
                gadti_existed=gadti_existed,
            )
            sys.exit(0)
        sys.stdout.flush()
        sys.stderr.flush()
        # Log before blocking so a SIGKILL from the driver's timeout still leaves the record.
        record_end(
            injected=True,
            injected_ok=True,
            compiler_returncode=0,
            exit_code=None,
            stalled=True,
            ml_path=str(ml_path),
            ml_existed=ml_existed,
            gadti_existed=gadti_existed,
        )
        while True:
            time.sleep(60)

    # export, tamper, and drop all require a fresh ML export from a successful compile.
    if rc != 0:
        record_end(
            injected=True,
            injected_ok=False,
            reason=f"compiler exited with {rc} before {mode} could apply",
            compiler_returncode=rc,
            exit_code=rc,
            ml_path=str(ml_path),
            ml_existed=ml_existed,
            gadti_existed=gadti_existed,
        )
        _exit_with_signed_returncode(rc)

    if "-no_ml" in driver_options:
        record_end(
            injected=True,
            injected_ok=False,
            reason=f"target compile passed -no_ml; {mode} needs an ML export",
            compiler_returncode=0,
            exit_code=0,
            ml_path=str(ml_path),
            ml_existed=ml_existed,
            gadti_existed=gadti_existed,
        )
        sys.exit(0)

    if not ml_existed:
        record_end(
            injected=True,
            injected_ok=False,
            reason=f"compiler produced no .ml file ({ml_path.name}); {mode} could not apply",
            compiler_returncode=0,
            exit_code=0,
            ml_path=str(ml_path),
            ml_existed=False,
            gadti_existed=gadti_existed,
        )
        sys.exit(0)

    if ml_existed_before and not overwrite_ml:
        record_end(
            injected=True,
            injected_ok=False,
            reason=f"existing {ml_path.name} was not overwritten because -overwrite_ml was omitted",
            compiler_returncode=0,
            exit_code=0,
            ml_path=str(ml_path),
            ml_existed=True,
            gadti_existed=gadti_existed,
        )
        sys.exit(0)

    if not ml_written:
        record_end(
            injected=True,
            injected_ok=False,
            reason=f"compiler did not replace existing {ml_path.name}; {mode} will not modify a stale export",
            compiler_returncode=0,
            exit_code=0,
            ml_path=str(ml_path),
            ml_existed=True,
            gadti_existed=gadti_existed,
        )
        sys.exit(0)

    if mode == "export":
        failed_path = Path(str(ml_path) + ".failed")
        ml_path.replace(failed_path)
        message = config["message"] or f"injected export failure: {source.stem}"
        sys.stderr.write(message + "\n")
        sys.stderr.flush()
        record_end(
            injected=True,
            injected_ok=True,
            compiler_returncode=0,
            exit_code=config["exit_code"],
            ml_path=str(ml_path),
            ml_existed=True,
            gadti_existed=gadti_existed,
        )
        sys.exit(config["exit_code"])

    if mode == "tamper":
        code = config["tamper_exit_code"]
        if config["tamper_on"] == "stdin":
            snippet = f'\nlet () = if Sys.argv.(0) = "-stdin" then exit {code}\n'
        else:
            snippet = f"\nlet () = exit {code}\n"
        with open(ml_path, "a", encoding="utf-8") as handle:
            handle.write(snippet)
        record_end(
            injected=True,
            injected_ok=True,
            compiler_returncode=0,
            exit_code=0,
            ml_path=str(ml_path),
            ml_existed=True,
            gadti_existed=gadti_existed,
        )
        sys.exit(0)

    if mode == "drop":
        ml_path.unlink()
        record_end(
            injected=True,
            injected_ok=True,
            compiler_returncode=0,
            exit_code=0,
            ml_path=str(ml_path),
            ml_existed=True,
            gadti_existed=gadti_existed,
        )
        sys.exit(0)

    raise ValueError(f"unknown mode: {mode!r}")


def _run_ocaml_shim(state_dir, argv):
    state_dir = Path(state_dir)
    config = json.loads((state_dir / "config.json").read_text(encoding="utf-8"))
    real_ocaml = config["real_ocaml"]
    token = os.environ.pop("JCA_CONTROL_COMPILE_TOKEN", "")
    declared_source = os.environ.pop("JCA_CONTROL_PROBE_SOURCE", "") or None
    probe = replay_support._ocaml_script(argv)
    script = os.path.realpath(probe) if probe is not None else None
    lock_path = state_dir / "ocaml.lock"
    seq_path = state_dir / "ocaml_seq.txt"
    log_path = state_dir / "ocaml.jsonl"

    with open(lock_path, "a+", encoding="utf-8") as lock_file:
        fcntl.flock(lock_file.fileno(), fcntl.LOCK_EX)
        try:
            call_id = int(seq_path.read_text(encoding="utf-8").strip()) + 1 if seq_path.exists() else 1
            seq_path.write_text(str(call_id), encoding="utf-8")
            _append_jsonl(log_path, {
                "kind": "start",
                "id": call_id,
                "argv": list(argv),
                "stdin": "-stdin" in argv,
                "compile_token": token,
                "script_path": script,
                "declared_source": declared_source,
            })
        finally:
            fcntl.flock(lock_file.fileno(), fcntl.LOCK_UN)

    rc, launch_error = _run_child_tied_to_parent([real_ocaml, *argv], status_dir=state_dir)

    with open(lock_path, "a+", encoding="utf-8") as lock_file:
        fcntl.flock(lock_file.fileno(), fcntl.LOCK_EX)
        try:
            end_record = {
                "kind": "end",
                "id": call_id,
                "returncode": rc,
            }
            if launch_error is not None:
                end_record["launch_error"] = launch_error
            _append_jsonl(log_path, end_record)
        finally:
            fcntl.flock(lock_file.fileno(), fcntl.LOCK_UN)

    if launch_error is not None:
        sys.stderr.write(f"replay_controls: failed to launch ocaml {real_ocaml}: {launch_error}\n")
        sys.stderr.flush()
        sys.exit(126)
    _exit_with_signed_returncode(rc)


def _merge_compiles(log_path):
    merged = {}
    for record in _read_jsonl(log_path):
        idx = record["compile_index"]
        entry = merged.setdefault(idx, {})
        for key, value in record.items():
            if key != "kind":
                entry[key] = value
    return [merged[idx] for idx in sorted(merged)]


def _merge_ocaml_runs(log_path):
    merged = {}
    for record in _read_jsonl(log_path):
        call_id = record["id"]
        entry = merged.setdefault(call_id, {"returncode": None})
        for key, value in record.items():
            if key != "kind":
                entry[key] = value
    return [merged[call_id] for call_id in sorted(merged)]


def _attribute_ocaml_runs(compiles, ocaml_runs, compiler):
    # A file probe can refer back to a compile before the most recent one on its thread.
    launches = {}
    for compile in compiles:
        token = compile.pop("compile_token")
        previous = compile.pop("previous_token")
        path = compile.pop("output_path")
        if token:
            launches[token] = (compile["compile_index"], previous, path)

    for run in ocaml_runs:
        token = run.pop("compile_token")
        script = run.pop("script_path")
        declared = run.pop("declared_source", None)
        target_path = script if script is not None else (declared if run["stdin"] else None)
        uses_stdin_fallback = run["stdin"] and target_path is None
        compile_index = None
        attribution = None
        while (uses_stdin_fallback or target_path is not None) and token in launches:
            index, token, output = launches[token]
            if uses_stdin_fallback or output == target_path:
                compile_index = index
                attribution = "latest-compile" if uses_stdin_fallback else "output-path"
                break
        run["compile_index"] = compile_index
        run["compiler"] = compiler if compile_index is not None else None
        run["attribution"] = attribution


def parse_report(stdout):
    """Parse replay_support._Replay.report's block from stdout, or None if absent.

    Reads only from the last `Behaviour of ` line through the first following `replay:`
    summary line. Leaves all other output unparsed.
    """
    lines = stdout.splitlines()
    headers = [i for i, line in enumerate(lines) if line.startswith("Behaviour of ")]
    if not headers:
        return None
    start = headers[-1]
    programs = []
    current = None
    summary = None
    for line in lines[start + 1:]:
        if line.startswith(replay_support.SUMMARY_PREFIX):
            summary = line
            break
        match = _PROGRAM_ROW_RE.match(line)
        if match:
            current = {
                "status": match.group(1),
                "seconds": float(match.group(2)),
                "label": match.group(3),
                "differences": [],
                "unfinished": [],
            }
            programs.append(current)
        elif current is not None and line.startswith(_UNFINISHED_PREFIX):
            raw = line[len(_UNFINISHED_PREFIX):]
            current["unfinished"].extend(part.strip() for part in raw.split(",") if part.strip())
        elif current is not None and line.startswith(_DETAIL_PREFIX):
            current["differences"].append(line[len(_DETAIL_PREFIX):])
    if summary is None:
        return None
    return {
        "header": lines[start],
        "programs": programs,
        "summary": summary,
    }


def _write_shim(path, flag, state_dir):
    script = (
        "#!/bin/sh\n"
        "unset JCA_CONTROL_AUDIT_LOG\n"
        'if [ -n "${JCA_CONTROL_CLEAN_PYTHONPATH+x}" ]; then\n'
        '  export PYTHONPATH="$JCA_CONTROL_CLEAN_PYTHONPATH"\n'
        "else\n"
        "  unset PYTHONPATH\n"
        "fi\n"
        "unset JCA_CONTROL_CLEAN_PYTHONPATH\n"
        f"exec {shlex.quote(sys.executable)} {shlex.quote(str(Path(__file__).resolve()))} "
        f'{flag} {shlex.quote(str(state_dir))} "$@"\n'
    )
    path.write_text(script, encoding="utf-8")
    path.chmod(0o755)


def _git_root():
    return Path(
        subprocess.run(
            ["git", "rev-parse", "--show-toplevel"],
            cwd=HERE,
            text=True,
            capture_output=True,
            check=True,
        ).stdout.strip()
    )


def _resolve_git_commit(rev, repo_root):
    proc = subprocess.run(
        ["git", "rev-parse", "--verify", f"{rev}^{{commit}}"],
        cwd=repo_root,
        text=True,
        capture_output=True,
    )
    if proc.returncode != 0:
        detail = (proc.stderr or proc.stdout).strip()
        raise ValueError(f"cannot resolve git revision {rev!r}: {detail}")
    return proc.stdout.strip()


def _extract_archive(commit_sha, dest_dir, repo_root):
    # Archive the whole commit so drivers that read tracked fixtures outside
    # jca/agent-collab (such as thesis-review-45.py reading examples/*.gadt)
    # find them at their repository-relative paths.
    rel_collab = str(HERE.relative_to(repo_root))
    proc = subprocess.run(
        ["git", "archive", "--format=tar", commit_sha],
        cwd=repo_root,
        capture_output=True,
    )
    if proc.returncode != 0:
        detail = proc.stderr.decode("utf-8", errors="replace").strip()
        raise ValueError(f"git archive failed for {commit_sha}: {detail}")
    with tarfile.open(fileobj=io.BytesIO(proc.stdout), mode="r:") as archive:
        if hasattr(tarfile, "data_filter"):
            archive.extractall(dest_dir, filter="data")
        else:
            archive.extractall(dest_dir)
    return dest_dir / rel_collab


def _resolve_driver(driver_arg, *, git_rev=None):
    """Return (driver_rel_or_abs, is_in_collab) for validation before running."""
    candidate = Path(driver_arg)
    if git_rev is not None:
        if candidate.is_absolute():
            resolved = candidate.resolve()
            try:
                return resolved.relative_to(HERE), True
            except ValueError as err:
                raise ValueError(
                    f"--base/--compare-base requires a driver inside {HERE}: {driver_arg}"
                ) from err
        # Accept repository-relative paths such as `jca/agent-collab/thesis-review-61.py`
        # as well as bare names relative to `jca/agent-collab/`.
        from_cwd = (Path.cwd() / candidate).resolve()
        try:
            return from_cwd.relative_to(HERE), True
        except ValueError:
            pass
        resolved = (HERE / candidate).resolve()
        try:
            return resolved.relative_to(HERE), True
        except ValueError as err:
            raise ValueError(
                f"driver path escapes {HERE}: {driver_arg}"
            ) from err

    if (HERE / candidate).is_file():
        resolved = (HERE / candidate).resolve()
        try:
            return resolved.relative_to(HERE), True
        except ValueError:
            return resolved, False
    if candidate.is_file():
        resolved = candidate.resolve()
        try:
            return resolved.relative_to(HERE), True
        except ValueError:
            return resolved, False
    raise FileNotFoundError(f"driver not found: {driver_arg}")


def _build_driver_command(driver_path, wrapper_path, *, driver_args=(), use_contract_options=True):
    contract = replay_support.guard_keywords(driver_path)
    if contract is None:
        raise ValueError(
            f"{driver_path} does not call replay_support.guard(...); cannot infer its compiler flag"
        )
    compiler_spec = contract.get("compiler")
    if compiler_spec == "positional":
        compiler_args = [str(wrapper_path)]
    elif isinstance(compiler_spec, str) and compiler_spec.startswith("-"):
        compiler_args = [compiler_spec, str(wrapper_path)]
    else:
        raise ValueError(f"unsupported compiler contract in {driver_path}: {compiler_spec!r}")
    command = [sys.executable, str(driver_path), *compiler_args]
    if use_contract_options:
        command.extend(str(opt) for opt in contract.get("options", ()))
    command.extend(str(arg) for arg in driver_args)
    return command


def _summarize_observed_compiles(compiles):
    if not compiles:
        return "no compiles ran"
    parts = []
    for entry in compiles[:12]:
        opts = " ".join(entry.get("options", ()))
        desc = f"#{entry['compile_index']} {entry['filename']}"
        if opts:
            desc += f" ({opts})"
        parts.append(desc)
    suffix = f", ... ({len(compiles)} total)" if len(compiles) > 12 else ""
    return "; ".join(parts) + suffix


def _resolve_compiler(compiler):
    """Resolve an explicit path (without PATH fallback) or a bare command on PATH."""
    raw = os.fspath(compiler)
    has_sep = os.sep in raw or (os.altsep is not None and os.altsep in raw)
    if has_sep:
        candidate = Path(raw)
        if not candidate.exists():
            raise FileNotFoundError(f"compiler not found: {raw}")
    else:
        found = shutil.which(raw)
        if not found:
            raise FileNotFoundError(f"compiler not found on PATH: {raw}")
        candidate = Path(found)
    return validate_executable_file(candidate)


def _missing_differs(injected, report):
    """Labels of injected compiles that have no `differs` row of their own in the report."""
    # The label replay_support gives a compile's report row.
    expected = Counter(f"{c['program']} {' '.join(c['options'])}".strip() for c in injected)
    named = Counter(p["label"] for p in report["programs"] if p["status"] == "differs")
    return list((expected - named).elements())


def run_control(
    driver_path,
    compiler,
    *,
    mode="none",
    target=Target(),
    revision="injected",
    strict=False,
    check_timeout=None,
    stall_timeout=None,
    timeout=1800,
    exit_code=1,
    tamper_on="stdin",
    tamper_exit_code=3,
    message=None,
    driver_args=(),
    use_contract_options=True,
    driver_root=None,
    label="worktree",
    expect_differs=False,
):
    """Run one driver under the injected-failure wrapper, audit hook, and ocaml shim."""
    if mode not in MODES:
        raise ValueError(f"invalid mode {mode!r}; expected one of {MODES}")
    if tamper_on not in TAMPER_ON:
        raise ValueError(f"invalid tamper_on {tamper_on!r}; expected one of {TAMPER_ON}")
    if stall_timeout is not None:
        if mode != "stall":
            raise ValueError("--stall-timeout can only be used with mode='stall'")
        if isinstance(stall_timeout, bool) or not isinstance(stall_timeout, (int, float)):
            raise ValueError(f"invalid stall_timeout {stall_timeout!r}; expected a positive number")
        stall_timeout = float(stall_timeout)
        if not math.isfinite(stall_timeout) or stall_timeout <= 0:
            raise ValueError(
                f"invalid stall_timeout {stall_timeout!r}; expected a positive finite number"
            )
    if expect_differs and (mode == "none" or strict):
        raise ValueError("expect_differs needs an injecting mode and report mode")

    driver_path = Path(driver_path).resolve(strict=True)
    compiler_path = _resolve_compiler(compiler)

    import_root = Path(driver_root).resolve() if driver_root is not None else HERE
    found_ocaml = shutil.which("ocaml")
    real_ocaml = str(Path(found_ocaml).resolve()) if found_ocaml else None

    with TemporaryDirectory(prefix="jca-control-") as tmp:
        state_dir = Path(tmp)
        audit_dir = state_dir / "audit"
        compiler_dir = state_dir / "compiler"
        bin_dir = state_dir / "bin"
        audit_dir.mkdir()
        compiler_dir.mkdir()
        bin_dir.mkdir()

        audit_log = state_dir / "audit.jsonl"
        (audit_dir / "sitecustomize.py").write_text(_SITECUSTOMIZE_SOURCE, encoding="utf-8")

        config = {
            "compiler": str(compiler_path),
            "real_ocaml": real_ocaml,
            "mode": mode,
            "target": target.to_dict(),
            "check_timeout": check_timeout,
            "stall_timeout": stall_timeout,
            "exit_code": exit_code,
            "tamper_on": tamper_on,
            "tamper_exit_code": tamper_exit_code,
            "message": message,
        }
        (state_dir / "config.json").write_text(json.dumps(config, sort_keys=True), encoding="utf-8")

        wrapper_path = compiler_dir / "invargent"
        _write_shim(wrapper_path, "--_wrapper", state_dir)

        env = dict(os.environ)
        env.pop("JCA_COMPILER_REVISION", None)
        env.pop("JCA_SAVE_PROGRAMS", None)
        env.pop("JCA_CHECK_TIMEOUT_MS", None)
        env.pop(replay_support.COMPILER_TIMEOUT_VARIABLE, None)
        env.pop(replay_support.COMPILER_TIMEOUT_ACK_VARIABLE, None)

        effective_revision = None if strict else revision
        if effective_revision is not None:
            env["JCA_COMPILER_REVISION"] = effective_revision
        if check_timeout is not None:
            env["JCA_CHECK_TIMEOUT_MS"] = str(check_timeout)
        if stall_timeout is not None:
            env[replay_support.COMPILER_TIMEOUT_VARIABLE] = repr(stall_timeout)

        # Preserve caller PYTHONPATH (resolving relative entries before changing cwd)
        # so compiler and ocaml shims restore it cleanly without the audit directory.
        caller_cwd = Path.cwd()
        raw_pp = env.get("PYTHONPATH")
        clean_entries = []
        if raw_pp:
            for item in raw_pp.split(os.pathsep):
                if not item:
                    continue
                p = Path(item)
                clean_entries.append(str(p if p.is_absolute() else (caller_cwd / p).resolve()))
            env["JCA_CONTROL_CLEAN_PYTHONPATH"] = os.pathsep.join(clean_entries)
        else:
            env.pop("JCA_CONTROL_CLEAN_PYTHONPATH", None)

        env["PYTHONPATH"] = os.pathsep.join([str(audit_dir), str(import_root), *clean_entries])
        env["JCA_CONTROL_AUDIT_LOG"] = str(audit_log)
        env["JCA_CONTROL_COMPILER_WRAPPER"] = str(wrapper_path.resolve())
        for stale in (
            "JCA_CONTROL_COMPILE_TOKEN",
            "JCA_CONTROL_PREVIOUS_TOKEN",
            "JCA_CONTROL_PROBE_SOURCE",
        ):
            env.pop(stale, None)

        if real_ocaml:
            _write_shim(bin_dir / "ocaml", "--_ocaml-shim", state_dir)
            old_path = env.get("PATH", "")
            env["PATH"] = f"{bin_dir}{os.pathsep}{old_path}" if old_path else str(bin_dir)

        command = _build_driver_command(
            driver_path,
            wrapper_path,
            driver_args=driver_args,
            use_contract_options=use_contract_options,
        )

        start = time.monotonic()
        process, sup_w_fd, sup_status_path = _popen_supervised(
            command,
            cwd=driver_path.parent,
            env=env,
            text=True,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            status_dir=state_dir,
        )
        timed_out = False
        driver_launch_error = None
        try:
            stdout, stderr = process.communicate(timeout=timeout)
            returncode, driver_launch_error = _decode_supervisor_status(
                _read_status_file(sup_status_path), process.returncode
            )
        except subprocess.TimeoutExpired:
            timed_out = True
            try:
                os.close(sup_w_fd)
            except OSError:
                pass
            sup_w_fd = None
            try:
                os.killpg(process.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            stdout, stderr = process.communicate()
            returncode = None
        except BaseException:
            if sup_w_fd is not None:
                try:
                    os.close(sup_w_fd)
                except OSError:
                    pass
                sup_w_fd = None
            try:
                os.killpg(process.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            process.wait()
            raise
        finally:
            for stream in (process.stdout, process.stderr):
                if stream is not None:
                    try:
                        stream.close()
                    except OSError:
                        pass
            if sup_w_fd is not None:
                try:
                    os.close(sup_w_fd)
                except OSError:
                    pass
            _unlink_quiet(sup_status_path)
        seconds = time.monotonic() - start

        compiles = _merge_compiles(state_dir / "compiles.jsonl")
        ocaml_runs = _merge_ocaml_runs(state_dir / "ocaml.jsonl")
        _attribute_ocaml_runs(compiles, ocaml_runs, str(compiler_path))
        ml_writes = _read_jsonl(audit_log)
        launch_errors = _read_jsonl(state_dir / "launch_errors.jsonl")

    injected = [c for c in compiles if c.get("will_inject")]
    report = parse_report(stdout)

    errors = []

    def fail(kind, message):
        errors.append(ControlError(kind, message))

    if timed_out:
        fail("timeout", f"driver timed out after {timeout} s")
    if driver_launch_error is not None:
        fail("launch", f"failed to launch driver: {driver_launch_error}")
    for entry in launch_errors:
        fail("launch", f"failed to launch {entry['kind']}: {entry['error']}")
    for entry in compiles:
        if entry.get("launch_error"):
            fail(
                "launch",
                f"failed to launch compiler on compile #{entry['compile_index']} "
                f"({entry['filename']}): {entry['launch_error']}",
            )
    for entry in ocaml_runs:
        if entry.get("launch_error"):
            fail("launch", f"failed to launch ocaml on run #{entry['id']}: {entry['launch_error']}")
    if not strict and not timed_out and driver_launch_error is None and returncode != 0:
        fail("driver", f"driver exited with {returncode}")
    if mode != "none":
        if not injected:
            fail(
                "injection",
                f"injection target {target.to_dict()} matched 0 compiles "
                f"(saw: {_summarize_observed_compiles(compiles)})",
            )
        else:
            for entry in injected:
                if entry.get("injected_ok") is not True and not entry.get("launch_error"):
                    reason = entry.get("reason") or "injection did not complete"
                    fail(
                        "injection",
                        f"injection {mode} on compile #{entry['compile_index']} "
                        f"({entry['filename']}) failed: {reason}",
                    )
    if expect_differs and not errors:
        if report is None:
            fail("report", "--expect-differs: the driver printed no report")
        else:
            for missing in _missing_differs(injected, report):
                fail(
                    "report",
                    f"--expect-differs: no `differs` row in the report names {missing}",
                )

    return ControlResult(
        label=label,
        driver=driver_path.name,
        compiler=str(compiler_path),
        mode=mode,
        target=target.to_dict(),
        revision=effective_revision,
        returncode=returncode,
        timed_out=timed_out,
        seconds=seconds,
        compiles=compiles,
        injected=injected,
        ocaml_runs=ocaml_runs,
        ml_writes=ml_writes,
        report=report,
        errors=errors,
        stdout=stdout,
        stderr=stderr,
        stall_timeout=stall_timeout,
    )


def format_result(result, *, show_output=False):
    header_parts = [f"mode={result.mode}"]
    if result.stall_timeout is not None:
        header_parts.append(f"stall_timeout={result.stall_timeout:g} s")
    header_parts.extend([f"rc={result.returncode}", f"{result.seconds:.1f} s"])
    lines = [
        f"=== {result.label}: {result.driver} ({', '.join(header_parts)}) ===",
        f"Compiler: {result.compiler}",
    ]
    if result.mode != "none":
        t = result.target
        target_parts = []
        if t["program"] is not None:
            target_parts.append(f"program={t['program']}")
        if t["options"]:
            target_parts.append(f"options={t['options']}")
        target_parts.append(f"occurrence={t['occurrence']}")
        lines.append(f"Target: {', '.join(target_parts)}")

    lines.append(f"Compiles: {len(result.compiles)} total, {len(result.injected)} injected")
    if result.mode == "none":
        for c in result.compiles:
            opts = " ".join(c.get("options", ()))
            lines.append(
                f"  #{c['compile_index']} {c['filename']} "
                f"(prog#{c['program_occurrence']}, rc={c.get('exit_code')})"
                + (f" [{opts}]" if opts else "")
            )
    else:
        for c in result.injected:
            opts = " ".join(c.get("options", ()))
            status = "ok" if c.get("injected_ok") else f"FAILED: {c.get('reason')}"
            lines.append(
                f"  injected #{c['compile_index']} {c['filename']} "
                f"(prog#{c['program_occurrence']}, match#{c['match_occurrence']}, {status})"
                + (f" [{opts}]" if opts else "")
            )

    lines.append(f"OCaml runs: {len(result.ocaml_runs)}")
    for run in result.ocaml_runs:
        args_display = " ".join(
            Path(a).name if a.endswith(".ml") else a for a in run.get("argv", ())
        )
        origin = run["compile_index"]
        if run["attribution"] == "latest-compile":
            attribution = f"latest compile #{origin} on thread"
        elif run["attribution"] == "output-path":
            attribution = f"compile #{origin} by output path"
        else:
            attribution = "unattributed"
        lines.append(f"  #{run['id']} ocaml {args_display} -> rc={run.get('returncode')} ({attribution})")

    lines.append(f"Python writable .ml opens: {len(result.ml_writes)}")
    for write in result.ml_writes:
        detail = f"mode={write['mode']!r}" if write.get("mode") is not None else f"flags={write.get('flags')}"
        lines.append(f"  {write['event']} {write['filename']} ({detail})")

    if result.report is not None:
        differing = [p for p in result.report["programs"] if p["status"] == "differs"]
        lines.append(f"Report: {result.report['summary']}")
        for prog in differing:
            lines.append(f"  differs: {prog['label']}")
            for diff in prog["differences"]:
                lines.append(f"    - {diff}")
            if prog["unfinished"]:
                lines.append(f"    unfinished: {', '.join(prog['unfinished'])}")
    elif result.revision is not None:
        lines.append("Report: (none)")

    if result.errors:
        lines.append("Errors:")
        for err in result.errors:
            lines.append(f"  ! {err.message}")
        if not show_output:
            tail = (result.stderr or result.stdout).splitlines()[-15:]
            if tail:
                lines.append("Output tail:")
                for line in tail:
                    lines.append(f"  | {line}")

    if show_output:
        if result.stdout:
            lines.append("--- stdout ---")
            lines.append(result.stdout.rstrip("\n"))
        if result.stderr:
            lines.append("--- stderr ---")
            lines.append(result.stderr.rstrip("\n"))

    return "\n".join(lines)


def _parse_occurrence(raw):
    if raw == "all":
        return "all"
    try:
        value = int(raw)
    except ValueError as err:
        raise argparse.ArgumentTypeError("occurrence must be a positive integer or 'all'") from err
    if value < 1:
        raise argparse.ArgumentTypeError("occurrence must be >= 1 or 'all'")
    return value


def _nonzero_exit_code(raw):
    try:
        value = int(raw)
    except ValueError as err:
        raise argparse.ArgumentTypeError("exit code must be an integer") from err
    if not (1 <= value <= 255):
        raise argparse.ArgumentTypeError("exit code must be between 1 and 255")
    return value


def _positive_timeout(raw):
    try:
        value = float(raw)
    except ValueError as err:
        raise argparse.ArgumentTypeError("timeout must be a positive number") from err
    if not math.isfinite(value) or value <= 0:
        raise argparse.ArgumentTypeError("timeout must be positive and finite")
    return value


def _write_logs(log_dir, results):
    log_dir = Path(log_dir)
    log_dir.mkdir(parents=True, exist_ok=True)
    for res in results:
        safe = re.sub(r"[^A-Za-z0-9._-]+", "_", res.label)
        (log_dir / f"{safe}.json").write_text(
            json.dumps(res.to_dict(include_output=False), indent=2, sort_keys=True) + "\n",
            encoding="utf-8",
        )
        combined = res.stdout
        if res.stderr:
            combined += ("\n--- stderr ---\n" if combined else "") + res.stderr
        (log_dir / f"{safe}.log").write_text(combined, encoding="utf-8")


def _bind_flag_values(argv, flags):
    """Turn `--flag -val` into `--flag=-val` so options starting with `-` parse as values."""
    out = []
    i = 0
    while i < len(argv):
        tok = argv[i]
        if tok == "--":
            out.extend(argv[i:])
            break
        if tok in flags and i + 1 < len(argv):
            out.append(f"{tok}={argv[i + 1]}")
            i += 2
            continue
        out.append(tok)
        i += 1
    return out


def main(argv=None):
    argv = list(sys.argv[1:] if argv is None else argv)
    # Internal entry points for supervision, the compiler wrapper, and the ocaml PATH shim.
    if len(argv) >= 6 and argv[0] == "--_supervise" and argv[4] == "--":
        child_stderr = None if argv[3] == "-" else int(argv[3])
        _run_supervisor(int(argv[1]), argv[2], argv[5:], child_stderr=child_stderr)
        return
    if len(argv) >= 2 and argv[0] == "--_wrapper":
        _run_wrapper(argv[1], argv[2:])
        return
    if len(argv) >= 2 and argv[0] == "--_ocaml-shim":
        _run_ocaml_shim(argv[1], argv[2:])
        return

    parser = argparse.ArgumentParser(
        description=__doc__,
        formatter_class=argparse.RawDescriptionHelpFormatter,
    )
    parser.add_argument("driver", help="driver script in jca/agent-collab (or a path to one)")
    parser.add_argument("--compiler", required=True, help="InvarGenT executable")
    parser.add_argument("--mode", choices=MODES, default="none", help="failure mode to inject (default: none)")
    parser.add_argument("--program", help="target .gadt stem or filename (required unless --option or mode=none)")
    parser.add_argument(
        "--option",
        dest="options",
        action="append",
        default=[],
        help="compiler argv token required to match target (repeatable)",
    )
    parser.add_argument(
        "--occurrence",
        type=_parse_occurrence,
        default=None,
        help="1-based matching compile index, or 'all' (default: 1)",
    )
    parser.add_argument(
        "--exit-code",
        type=_nonzero_exit_code,
        default=1,
        help="non-zero exit code for reject/export (default: 1)",
    )
    parser.add_argument(
        "--tamper-on",
        choices=TAMPER_ON,
        default="stdin",
        help="when tamper exits: stdin (Sys.argv.(0) = \"-stdin\", default) or always",
    )
    parser.add_argument(
        "--tamper-exit-code",
        type=_nonzero_exit_code,
        default=3,
        help="non-zero exit code for tamper (default: 3)",
    )
    parser.add_argument(
        "--expect-differs",
        action="store_true",
        help="fail unless the driver's report names every injected compile as differing",
    )
    parser.add_argument("--message", help="custom stderr line for reject/export")
    parser.add_argument(
        "--revision",
        default="injected",
        help="JCA_COMPILER_REVISION value for report mode (default: injected)",
    )
    parser.add_argument(
        "--strict",
        action="store_true",
        help="leave JCA_COMPILER_REVISION unset so the driver runs in strict mode",
    )
    parser.add_argument(
        "--check-timeout",
        type=int,
        metavar="MS",
        help="prepend -check_timeout MS to every .gadt compile and export JCA_CHECK_TIMEOUT_MS",
    )
    parser.add_argument(
        "--stall-timeout",
        type=_positive_timeout,
        metavar="SECONDS",
        help="cap compiler subprocess timeouts in --mode stall via replay_support.compiler_timeout",
    )
    parser.add_argument(
        "--timeout",
        type=int,
        default=1800,
        help="outer wall-clock limit in seconds per driver run (default: 1800)",
    )
    parser.add_argument(
        "--driver-arg",
        dest="driver_args",
        action="append",
        default=[],
        help="extra argument appended to the driver command (repeatable)",
    )
    parser.add_argument(
        "--no-contract-options",
        action="store_true",
        help="do not automatically append options from replay_support.guard",
    )
    base_group = parser.add_mutually_exclusive_group()
    base_group.add_argument(
        "--base",
        metavar="REV",
        help="extract jca/agent-collab from git REV with git archive and run only that tree",
    )
    base_group.add_argument(
        "--compare-base",
        metavar="REV",
        help="run the same control on git REV (via git archive) and on the current worktree",
    )
    parser.add_argument("--json", action="store_true", help="print structured JSON to stdout")
    parser.add_argument("--show-output", action="store_true", help="include full driver stdout/stderr")
    parser.add_argument("--log-dir", type=Path, help="save per-run .log and .json files to this directory")
    args = parser.parse_args(_bind_flag_values(argv, ("--option", "--driver-arg")))

    if args.check_timeout is not None and args.check_timeout < 0:
        parser.error("--check-timeout must be non-negative")
    if args.stall_timeout is not None and args.mode != "stall":
        parser.error("--stall-timeout can only be used with --mode stall")
    if args.expect_differs and args.mode == "none":
        parser.error("--expect-differs cannot be used with --mode none")
    if args.expect_differs and args.strict:
        parser.error("--expect-differs cannot be used with --strict, which prints no report")
    if args.timeout <= 0:
        parser.error("--timeout must be positive")
    if args.mode == "none":
        if args.program is not None or args.options or args.occurrence is not None:
            parser.error("--program, --option, and --occurrence cannot be used with --mode none")
        target = Target()
    else:
        if args.program is None and not args.options:
            parser.error(f"--mode {args.mode} requires --program and/or --option")
        target = Target(
            program=args.program,
            options=tuple(args.options),
            occurrence=1 if args.occurrence is None else args.occurrence,
        )

    try:
        compiler_path = _resolve_compiler(args.compiler)
    except (FileNotFoundError, ValueError) as err:
        parser.error(str(err))

    git_rev = args.base or args.compare_base
    try:
        driver_ref, in_collab = _resolve_driver(args.driver, git_rev=git_rev)
    except (FileNotFoundError, ValueError) as err:
        parser.error(str(err))

    worktree_driver = None
    if args.base is None:
        worktree_driver = (HERE / driver_ref) if in_collab else driver_ref
        if not worktree_driver.is_file():
            parser.error(f"driver not found in worktree: {worktree_driver}")

    common_kwargs = dict(
        mode=args.mode,
        target=target,
        revision=args.revision,
        strict=args.strict,
        check_timeout=args.check_timeout,
        stall_timeout=args.stall_timeout,
        timeout=args.timeout,
        exit_code=args.exit_code,
        tamper_on=args.tamper_on,
        tamper_exit_code=args.tamper_exit_code,
        message=args.message,
        driver_args=args.driver_args,
        use_contract_options=not args.no_contract_options,
        expect_differs=args.expect_differs,
    )

    results = []
    if git_rev is not None:
        repo_root = _git_root()
        try:
            commit_sha = _resolve_git_commit(git_rev, repo_root)
        except ValueError as err:
            parser.error(str(err))
        with TemporaryDirectory(prefix="jca-base-") as archive_tmp:
            try:
                archived_collab = _extract_archive(commit_sha, Path(archive_tmp), repo_root)
            except ValueError as err:
                sys.exit(str(err))
            base_driver = archived_collab / driver_ref
            if not base_driver.is_file():
                sys.exit(f"driver {driver_ref} does not exist at {git_rev} ({commit_sha[:8]})")
            results.append(
                run_control(
                    base_driver,
                    compiler_path,
                    driver_root=archived_collab,
                    label=f"base:{commit_sha[:8]}",
                    **common_kwargs,
                )
            )

    if args.base is None:
        results.append(
            run_control(
                worktree_driver,
                compiler_path,
                driver_root=HERE,
                label="worktree",
                **common_kwargs,
            )
        )

    if args.log_dir is not None:
        _write_logs(args.log_dir, results)

    if args.json:
        payload = (
            [r.to_dict(include_output=args.show_output) for r in results]
            if len(results) > 1
            else results[0].to_dict(include_output=args.show_output)
        )
        print(json.dumps(payload, indent=2, sort_keys=True))
    else:
        print("\n\n".join(format_result(r, show_output=args.show_output) for r in results))

    if any(r.errors for r in results):
        has_injection_error = any(e.kind == "injection" for r in results for e in r.errors)
        sys.exit(2 if has_injection_error else 1)
    sys.exit(0)


if __name__ == "__main__":
    main()
