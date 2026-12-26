"""Replay a driver against a compiler other than the one its note describes.

Every driver that takes an InvarGenT executable calls `guard` before its own
imports, naming the revision its note describes:

    import replay_support
    replay_support.guard(__name__, __file__, revision="41750f0", compiler="positional")

Run as recorded, a driver ignores the guard and stops at the first expectation
that fails. With JCA_COMPILER_REVISION set to the revision of the executable
under test, a driver whose note names another revision (or none) runs in
report mode instead. Report mode loads the driver, and the siblings it loads
with `runpy.run_path`, from their source with these changes made in memory:

- Each compiler run, recognised as a subprocess whose arguments name a `.gadt`
  file, is one program. Its time is measured. A run that gives no answer within
  the driver's time limit counts as a difference, and the driver gets an empty
  result with exit status -9. A subprocess that cannot be launched, the
  compiler or `ocaml`, fails the driver: that is the environment, not drift.
- A failed `assert` after a compiler run is a difference of the latest program
  the same thread compiled, and the driver goes on to the next statement. So is
  a subprocess that exits non-zero where the driver passed `check=True`, with
  one exception. For a direct `subprocess.run` of `ocaml [-noinit] FILE.ml`
  or of `ocaml -stdin` inside `probe_source(FILE.ml)`, the difference belongs
  to the latest compile attempt on that thread for that output path. Each
  path is relative to its subprocess's working directory. A leading script
  takes precedence over `-stdin` in its arguments. An unmatched script or
  declared path puts the difference under no program, as does
  a check on a thread that compiled nothing itself.
- Any other exception raised after a compiler run is a difference of that
  program too. The driver abandons the smallest statement, or `for` iteration,
  during which that program was compiled, and goes on after it.
- Until the next compile, an exception after a difference (say, from a variable
  the abandoned statement left unset) abandons just the statement that raised
  it. The report lists it under the last difference on that thread. The
  summary counts these statements because their checks did not run.
- Statements inside a driver's own `try` are left alone, so its handlers still
  see their exceptions. So are `while` loops, where abandoning an iteration
  could skip the step that ends the loop.

At the end the driver prints each program with its time and its differences,
then one line starting `replay:`, and exits 0.

A driver that cannot run some of its programs on this compiler calls `skip`
with their names and the reason, and `skip` prints one line. In report mode
the `replay:` line also counts and names the skipped programs, so its program
count can be compared with that of a run that compiled them.

For an assertion whose message is a CompletedProcess, the report shows the
exit status and the tails of the captured streams. Other assertion messages
keep their ordinary representation.

Report mode does not hide what cannot be a compiler's doing. A failed
assertion before the driver's first compiler run propagates as usual.
So does an exception in a later statement if the thread has recorded no
difference since its latest compile. If an exception escapes the driver
after a difference, the summary line says where the driver stopped.
Otherwise the driver fails as it would without report mode.

The keywords after `revision` are data for replay-all.py: `compiler` is
"positional" when the executable is the first positional argument, otherwise
the option that takes it; `options` are flags the replay adds because they
need nothing beyond that executable. With JCA_SAVE_PROGRAMS set to a
directory, each compiled program is copied there with its options, in either
mode, for timing and bisection without the driver. When JCA_CHECK_TIMEOUT_MS
is set (by replay-all.py `--check-timeout`), saved `.args` files prepend
`-check_timeout <ms>` and compiler subprocess timeouts are raised to leave
headroom for checker queries. When JCA_COMPILER_TIMEOUT_S is set (by
replay_controls.py `--stall-timeout`), `compiler_timeout` caps compiler
subprocess timeouts at that many seconds. `sorted_indices` and `index_names` probe
`-help` for `-num_is` once per compiler so drivers can emit either post-#158
sorted index syntax or legacy pre-#158 syntax.
"""
import argparse
import ast
import builtins
import contextlib
import math
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import sys
import threading
import time
import types

REVISION_VARIABLE = "JCA_COMPILER_REVISION"
SAVE_VARIABLE = "JCA_SAVE_PROGRAMS"
CHECK_TIMEOUT_VARIABLE = "JCA_CHECK_TIMEOUT_MS"
COMPILER_TIMEOUT_VARIABLE = "JCA_COMPILER_TIMEOUT_S"
COMPILER_TIMEOUT_ACK_VARIABLE = "JCA_COMPILER_TIMEOUT_APPLIED_S"
SUMMARY_PREFIX = "replay:"

DEFAULT_CHECK_TIMEOUT_MS = 10000
BASE_COMPILER_TIMEOUT_S = 60
# Headroom for Checker.max_reported (4) timed-out queries plus the shared
# diagnosis budget; passing obligations and invariant retries are not bounded
# by this.
CHECKER_HEADROOM_MULTIPLIER = 5
RLIMIT_ONLY_HEADROOM_S = 300

# replay-all.py calls os.waitid, which macOS builds of Python lack before 3.13.
# Elsewhere its floor is that of the reviews it runs.
REPLAY_ALL_PYTHON = (((3, 13), "os.waitid on macOS") if sys.platform == "darwin"
                     else ((3, 10), "zip(strict=True) in the reviews"))
# The suite and replay-all.py, which refuses a selection that includes it, share this.
INSTRUMENTED_TEST_PYTHON = ((3, 13, 4), "the requested timeout in TimeoutExpired")

_replay = None
_sorted_indices_cache = {}
_probe_source = threading.local()


def require_python(file, version, feature):
    """Exit unless this interpreter has `feature`, which needs Python `version`.

    Call it before any import that an older interpreter may lack, so that the
    message names the interpreter rather than the feature's own error."""
    if sys.version_info[:3] < version:
        needed, found = (".".join(map(str, v)) for v in (version, sys.version_info[:3]))
        sys.exit(f"{Path(file).name} needs Python {needed} or later for {feature}. "
                 f"{sys.executable} is Python {found}.")


def positive_timeout(raw):
    """An option's value as a positive, finite number of seconds.

    A limit that is not positive stops every run at once, and each would be
    reported as a real timeout. A whole number is returned as an int, so that
    a report prints it as the caller wrote it."""
    try:
        value = float(raw)
    except ValueError as err:
        raise argparse.ArgumentTypeError("timeout must be a positive number") from err
    if not math.isfinite(value) or value <= 0:
        raise argparse.ArgumentTypeError("timeout must be positive and finite")
    return int(value) if value.is_integer() else value


@contextlib.contextmanager
def probe_source(path):
    """Declare the exported `.ml` file a nested `ocaml -stdin` probe reads."""
    raw = os.fsdecode(os.fspath(path))
    if not raw:
        raise ValueError("probe_source path must be non-empty")
    previous = getattr(_probe_source, "path", None)
    _probe_source.path = raw
    try:
        yield
    finally:
        _probe_source.path = previous


def current_probe_source():
    """Return the thread's declared `.ml` source path for `ocaml -stdin`, or None."""
    return getattr(_probe_source, "path", None)


def skip(cases, reason):
    """Leave out the programs named in `cases` for `reason`, and say so."""
    print(f"Skipped {' and '.join(cases)} ({reason}).", flush=True)
    if _replay is not None:
        with _replay.lock:
            _replay.skipped.append((tuple(cases), reason))


def sorted_indices(compiler):
    """Return True when compiler distinguishes int and num index sorts (post-#158)."""
    resolved = Path(shutil.which(str(compiler)) or compiler).resolve()
    try:
        st = resolved.stat()
        key = (str(resolved), st.st_mtime_ns, st.st_size)
    except OSError:
        key = (str(resolved), None, None)
    if key not in _sorted_indices_cache:
        help_text = subprocess.run([compiler, "-help"], text=True, capture_output=True, check=True).stdout
        _sorted_indices_cache[key] = "-num_is" not in help_text
    return _sorted_indices_cache[key]


def float_options(compiler):
    """Select the float representation on compilers with a global numeric mode."""
    return () if sorted_indices(compiler) else ("-num_is", "float")


def index_names(compiler):
    """Return (public_names, family_var, integer_type) matching compiler's index-sort syntax."""
    if sorted_indices(compiler):
        return ("x", "y", "z"), "w", "Integer"
    return ("i", "j", "k"), "n", "Num"


def int_source(source, sorted_flag):
    """Rewrite int/Integer vs legacy num/Num syntax for integer-index programs."""
    src_sort, dst_sort = ("num", "int") if sorted_flag else ("int", "num")
    src_ty, dst_ty = ("Num", "Integer") if sorted_flag else ("Integer", "Num")
    lines = []
    for line in source.splitlines(keepends=True):
        if line.startswith("datatype ") and ":" in line:
            head, kind = line.split(":", 1)
            line = head + ":" + re.sub(rf"\b{src_sort}\b", dst_sort, kind)
        lines.append(re.sub(rf"\b{src_ty}\b", dst_ty, line))
    return "".join(lines)


def _env_check_timeout_ms():
    raw = os.environ.get(CHECK_TIMEOUT_VARIABLE)
    if raw is None or not raw.strip():
        return None
    value = int(raw)
    if value < 0:
        raise ValueError(f"{CHECK_TIMEOUT_VARIABLE} must be non-negative: {raw!r}")
    return value


def _env_compiler_timeout_s():
    raw = os.environ.get(COMPILER_TIMEOUT_VARIABLE)
    if raw is None or not raw.strip():
        return None
    value = float(raw)
    if not math.isfinite(value) or value <= 0:
        raise ValueError(f"{COMPILER_TIMEOUT_VARIABLE} must be positive and finite: {raw!r}")
    return value


def _effective_check_timeout_ms(args, *, default_ms=None):
    items = [str(a) for a in args]
    if "-no_check" in items:
        return None
    timeout_ms = None
    for i, arg in enumerate(items):
        if arg == "-check_timeout" and i + 1 < len(items):
            try:
                timeout_ms = int(items[i + 1])
            except ValueError:
                pass
    if timeout_ms is not None:
        return timeout_ms
    env_ms = _env_check_timeout_ms()
    return env_ms if env_ms is not None else default_ms


def compiler_timeout(base_timeout, extra=(), *, default_ms=None):
    """Scale a compiler subprocess timeout (seconds) for the active checker timeout and cap."""
    cap_s = _env_compiler_timeout_s()
    if base_timeout is None:
        return cap_s
    timeout = base_timeout
    timeout_ms = _effective_check_timeout_ms(extra, default_ms=default_ms)
    if timeout_ms is not None:
        headroom = (RLIMIT_ONLY_HEADROOM_S if timeout_ms <= 0
                    else (CHECKER_HEADROOM_MULTIPLIER * timeout_ms + 999) // 1000)
        timeout = max(timeout, BASE_COMPILER_TIMEOUT_S + headroom)
    if cap_s is not None:
        return min(timeout, cap_s)
    return timeout


def parse_printed_numeric_atoms(atoms, z3, sort):
    """Read one printed atom per string, with linear terms only.

    Atoms can be equality, ≤, min(a, b) ≤ c, c ≤ max(a, b),
    c=min/max(a, b), or the legacy min||max(a, b) disjunction.
    Terms are sums of signed variables, integer or fractional constants,
    and constant coefficients on variables. Products, nested extrema,
    quantifiers and whole signatures are outside this grammar.
    """
    def term(source):
        summands = []
        for part in re.split(r"\s+\+\s+", source.strip()):
            if var := re.fullmatch(r"(-?)([a-z]\w*)", part):
                value = sort(var[2])
                summands.append(-value if var[1] else value)
                continue
            number = r"[+-]?\d+(?:/\d+)?"
            literal = re.fullmatch(rf"(?:({number})|\(({number})\))(?:\s+([a-z]\w*))?", part)
            if not literal:
                raise ValueError(f"unsupported printed numeric term: {source!r}")
            value = z3.RealVal(literal[1] or literal[2])
            summands.append(value * sort(literal[3]) if literal[3] else value)
        return sum(summands)

    def extremum(source, operator):
        return re.fullmatch(rf"({operator})\s*\(([^,]+),([^,]+)\)", source)

    def parse(atom):
        if legacy := extremum(atom, r"min\|\|max"):
            return z3.Or(term(legacy[2]) <= 0, term(legacy[3]) <= 0)
        comparison = re.fullmatch(r"([^=≤]+)(=|≤)([^=≤]+)", atom)
        if not comparison:
            raise ValueError(f"unsupported printed numeric atom: {atom!r}")
        left, operator, right = comparison.groups()
        left, right = left.strip(), right.strip()
        if operator == "≤":
            if minimum := extremum(left, "min"):
                bound = term(right)
                return z3.Or(term(minimum[2]) <= bound, term(minimum[3]) <= bound)
            if maximum := extremum(right, "max"):
                bound = term(left)
                return z3.Or(bound <= term(maximum[2]), bound <= term(maximum[3]))
            return term(left) <= term(right)
        if choice := extremum(right, "min|max"):
            a, b = term(choice[2]), term(choice[3])
            return term(left) == z3.If(a <= b if choice[1] == "min" else a >= b, a, b)
        return term(left) == term(right)

    return [parse(atom.strip()) for atom in atoms]


def same_revision(expected, actual):
    """Abbreviated and full hashes of one commit match."""
    if not expected or not actual:
        return False
    n = min(len(expected), len(actual))
    return n >= 7 and expected[:n].lower() == actual[:n].lower()


def guard_keywords(path):
    """Keywords passed to `replay_support.guard(...)` in `path`, or None if absent."""
    tree = ast.parse(Path(path).read_text(encoding="utf-8"))
    for node in ast.walk(tree):
        if not isinstance(node, ast.Call) or not isinstance(node.func, ast.Attribute):
            continue
        if node.func.attr == "guard" and getattr(node.func.value, "id", None) == "replay_support":
            return {k.arg: ast.literal_eval(k.value) for k in node.keywords}
    return None


def guard(name, file, *, revision, compiler, options=()):
    if name != "__main__" or _replay is not None:
        return
    actual = os.environ.get(REVISION_VARIABLE)
    save = os.environ.get(SAVE_VARIABLE)
    if not actual or same_revision(revision, actual):
        if save or _env_check_timeout_ms() is not None or _env_compiler_timeout_s() is not None:
            saver = _Saver(Path(file), Path(save)) if save else None
            subprocess.run = _wrap_compiler_run(subprocess.run, saver)
        return
    _Replay(Path(file), revision, actual, save).run(sys.modules["__main__"])


def _program_file(args):
    if not isinstance(args, (list, tuple)) or not args:
        return None
    if Path(str(args[0])).name.startswith("ocaml"):
        return None
    files = [a for a in args[1:] if str(a).endswith(".gadt")]
    return Path(str(files[-1])) if files else None


def _options(args, source):
    return " ".join(str(a) for a in args[1:] if Path(str(a)) != source)


def _ml_output_path(source, driver_options):
    """Effective `.ml` path for a compile, honoring `-ml_file` (src/InvarGenT.ml)."""
    ml_arg = None
    i = 0
    while i < len(driver_options):
        if driver_options[i] == "-ml_file" and i + 1 < len(driver_options):
            ml_arg = driver_options[i + 1]
            i += 2
            continue
        i += 1
    if ml_arg:
        return Path(ml_arg)
    return source.with_suffix(".ml")


def _subprocess_path(path, cwd):
    return os.path.realpath(os.path.join(os.fsdecode(cwd or "."), path))


def _ocaml_script(argv):
    """Recognise `ocaml [-noinit] FILE.ml` before looking for -stdin in script arguments."""
    probe = next((arg for arg in argv if arg != "-noinit"), "")
    return probe if probe.endswith(".ml") and not probe.startswith("-") else None


class _Saver:
    """Copy each program a driver compiles, and its options, to a directory."""

    def __init__(self, driver, directory):
        self.driver = driver
        self.directory = directory
        self.count = 0
        self.lock = threading.Lock()

    def save(self, source, options):
        timeout_ms = _env_check_timeout_ms()
        if timeout_ms is not None:
            options = f"-check_timeout {timeout_ms} {options}".strip()
        with self.lock:
            self.count += 1
            stem = f"{self.driver.stem}-{self.count:03d}-{source.stem}"
        self.directory.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(source, self.directory / (stem + ".gadt"))
        (self.directory / (stem + ".args")).write_text(options + "\n", encoding="utf-8")


def _apply_compiler_timeout(args, kwargs):
    """Apply compiler_timeout to subprocess kwargs and acknowledge an active cap to the child."""
    cap_s = _env_compiler_timeout_s()
    effective_timeout = compiler_timeout(kwargs.get("timeout"), args[1:])
    if effective_timeout is not None:
        kwargs["timeout"] = effective_timeout
    if cap_s is not None and effective_timeout is not None:
        child_env = dict(os.environ if kwargs.get("env") is None else kwargs["env"])
        child_env[COMPILER_TIMEOUT_ACK_VARIABLE] = repr(effective_timeout)
        kwargs["env"] = child_env


def _wrap_compiler_run(original, saver=None):
    def run(args, *rest, **kwargs):
        source = _program_file(args)
        if source is not None:
            if saver is not None:
                saver.save(source, _options(args, source))
            _apply_compiler_timeout(args, kwargs)
        return original(args, *rest, **kwargs)
    return run


class _Program:
    def __init__(self, index, label):
        self.index = index
        self.label = label
        self.seconds = 0.0
        self.differences = []
        self.unfinished = []


def _call(name, *args):
    return ast.Call(ast.Name(name, ast.Load()), list(args), [])


class _Recover(ast.NodeTransformer):
    """Rewrite asserts as recorded checks, and let a statement that compiled a program fail alone.

    `assert test, msg` becomes `if not test: _jca_failed(msg, line, file)`.
    That statement, every expression statement, assignment and `return`, every
    `if`, `with` and `match` statement, and the body of every `for` loop run as

        _jca_mN = _jca_mark()
        try: <statement or body>
        except Exception as _jca_e: _jca_skip(_jca_e, _jca_mN)   (then `continue` in a loop)

    where `_jca_skip` re-raises unless this thread compiled a program since the
    mark, or recorded a difference since its latest compile.
    """
    SIMPLE = (ast.Expr, ast.Assign, ast.AugAssign, ast.AnnAssign, ast.Return)
    COMPOUND = (ast.If, ast.With, ast.AsyncWith) + ((ast.Match,) if hasattr(ast, "Match") else ())

    def __init__(self, file):
        self.file = file
        self.marks = 0
        self.in_try = 0

    def protect(self, body, node, *, loop=False):
        self.marks += 1
        mark = f"_jca_m{self.marks}"
        skip = ast.Expr(_call("_jca_skip", ast.Name("_jca_e", ast.Load()), ast.Name(mark, ast.Load())))
        handler = ast.ExceptHandler(ast.Name("Exception", ast.Load()), "_jca_e",
                                    [skip, ast.Continue()] if loop else [skip])
        statements = [ast.Assign([ast.Name(mark, ast.Store())], _call("_jca_mark")),
                      ast.Try(body, [handler], [], [])]
        for statement in statements:
            ast.copy_location(statement, node)
        return [ast.fix_missing_locations(s) for s in statements]

    def visit_Assert(self, node):
        call = _call("_jca_failed", node.msg or ast.Constant(None), ast.Constant(node.lineno),
                     ast.Constant(self.file))
        replacement = ast.If(ast.UnaryOp(ast.Not(), node.test), [ast.Expr(call)], [])
        ast.copy_location(replacement, node)
        return replacement if self.in_try else self.protect([replacement], node)

    def visit_Try(self, node):
        self.in_try += 1
        node.body = self.visit_list(node.body)
        self.in_try -= 1
        node.handlers = [self.visit(h) for h in node.handlers]
        node.orelse = self.visit_list(node.orelse)
        node.finalbody = self.visit_list(node.finalbody)
        return node

    visit_TryStar = visit_Try

    def visit_list(self, statements):
        result = []
        for statement in statements:
            visited = self.visit(statement)
            result.extend(visited if isinstance(visited, list) else [visited])
        return result

    def visit_FunctionDef(self, node):
        saved, self.in_try = self.in_try, 0
        self.generic_visit(node)
        self.in_try = saved
        return node

    visit_AsyncFunctionDef = visit_FunctionDef

    def visit_loop(self, node):
        self.generic_visit(node)
        if not self.in_try:
            node.body = self.protect(node.body, node, loop=True)
        return node

    visit_For = visit_AsyncFor = visit_loop

    def generic_visit(self, node):
        super().generic_visit(node)
        if self.in_try or any(isinstance(n, (ast.Yield, ast.YieldFrom, ast.Await))
                              for n in ast.walk(node)):
            return node
        if isinstance(node, self.COMPOUND + self.SIMPLE):
            return self.protect([node], node)
        return node


def _compile(path):
    tree = _Recover(path.name).visit(ast.parse(path.read_text(encoding="utf-8"), str(path)))
    return compile(ast.fix_missing_locations(tree), str(path), "exec")


def _empty_output(stream, kwargs):
    if stream is None and not kwargs.get("capture_output"):
        return None
    textual = any(kwargs.get(k) for k in ("text", "universal_newlines", "encoding", "errors"))
    return "" if textual else b""


def _one_line(text, limit=400):
    """The text on one line; a long one keeps its start and its end, where reports put the reason."""
    text = " ".join(str(text).split())
    if len(text) <= limit:
        return text
    half = (limit - 5) // 2
    return text[:half] + " ... " + text[-half:]


class _Replay:
    def __init__(self, driver, revision, actual, save):
        self.driver = driver
        self.revision = revision
        self.actual = actual
        self.programs = []
        self.unattributed = _Program(0, "(unattributed)")
        self.lock = threading.Lock()
        self.local = threading.local()
        self.saver = _Saver(driver, Path(save)) if save else None
        self.launch_failure = None
        self.skipped = []

    def own(self):
        return getattr(self.local, "program", None)

    def subprocess_owner(self, args, kwargs):
        if (isinstance(args, (list, tuple)) and args
                and not kwargs.get("shell") and kwargs.get("executable") is None
                and os.path.basename(os.fsdecode(args[0])) == "ocaml"):
            argv = [os.fsdecode(arg) for arg in args[1:]]
            probe = _ocaml_script(argv)
            if probe is None and "-stdin" in argv:
                probe = current_probe_source()
            if probe is not None:
                path = _subprocess_path(probe, kwargs.get("cwd"))
                return getattr(self.local, "outputs", {}).get(path)
        return self.own()

    def record(self, program, text):
        with self.lock:
            program.differences.append(_one_line(text))
        # Parsing a failed probe's result can raise after its declaration has ended.
        self.local.recovery = program

    def failed(self, detail, line, file):
        where = f"{file}:{line}"
        if not self.programs:
            raise AssertionError(f"{where}: {detail}" if detail is not None else where)
        if isinstance(detail, subprocess.CompletedProcess):
            stdout_tail = detail.stdout[-120:] if detail.stdout is not None else None
            stderr_tail = detail.stderr[-120:] if detail.stderr is not None else None
            message = (f"CompletedProcess(returncode={detail.returncode}, "
                       f"stdout_tail={stdout_tail!r}, stderr_tail={stderr_tail!r})")
        else:
            message = repr(detail) if detail is not None else "assertion failed"
        self.record(self.own() or self.unattributed, f"{where}: {message}")

    def mark(self):
        return getattr(self.local, "count", 0)

    def skip(self, error, mark):
        if self.launch_failure is not None:
            raise error
        program = self.own() if self.mark() > mark else getattr(self.local, "recovery", None)
        if program is None and self.programs:
            # Checks of results that worker threads compiled.
            program = self.unattributed
            if not program.differences:
                mark = -1
        frame, where = error.__traceback__, self.driver.name
        while frame is not None:
            if Path(frame.tb_frame.f_code.co_filename).parent == self.driver.parent:
                where = f"{Path(frame.tb_frame.f_code.co_filename).name}:{frame.tb_lineno}"
            frame = frame.tb_next
        if self.mark() > mark:
            self.record(program, f"{where}: {type(error).__name__}: {error}")
        elif program is not None and program.differences:
            with self.lock:
                program.unfinished.append(f"{where}: {type(error).__name__}")
        else:
            raise error

    def launch(self, original, args, rest, kwargs):
        """Run a subprocess; one that cannot be launched fails the driver, whatever came before."""
        try:
            return original(args, *rest, **kwargs)
        except OSError as error:
            self.launch_failure = error
            raise

    def subprocess_run(self, original):
        def run(args, *rest, **kwargs):
            source = _program_file(args)
            check = kwargs.pop("check", False)
            if source is None:
                result = self.launch(original, args, rest, kwargs)
                if check and result.returncode != 0:
                    if not self.programs:
                        raise subprocess.CalledProcessError(result.returncode, args,
                                                            result.stdout, result.stderr)
                    program = self.subprocess_owner(args, kwargs) or self.unattributed
                    self.record(program, f"{Path(str(args[0])).name} exited with {result.returncode}")
                return result
            options = _options(args, source)
            program = _Program(0, f"{source.stem} {options}".strip())
            if self.saver:
                self.saver.save(source, options)
            _apply_compiler_timeout(args, kwargs)
            start = time.monotonic()
            try:
                result = self.launch(original, args, rest, kwargs)
            except subprocess.TimeoutExpired as timeout:
                program.differences.append(f"no answer within {timeout.timeout:g} s")
                result = subprocess.CompletedProcess(
                    args, -9, _empty_output(kwargs.get("stdout"), kwargs),
                    _empty_output(kwargs.get("stderr"), kwargs))
            # A launch failure propagates before the program is counted.
            program.seconds = time.monotonic() - start
            with self.lock:
                self.programs.append(program)
                program.index = len(self.programs)
            self.local.program = program
            self.local.recovery = program
            self.local.count = self.mark() + 1
            argv = [os.fsdecode(arg) for arg in args[1:]]
            if "-no_ml" not in argv:
                output = _ml_output_path(source, argv)
                if not hasattr(self.local, "outputs"):
                    self.local.outputs = {}
                self.local.outputs[_subprocess_path(output, kwargs.get("cwd"))] = program
            if check and result.returncode != 0:
                self.record(program, f"the compiler exited with {result.returncode}")
            return result
        return run

    def hooks(self):
        return {"_jca_failed": self.failed, "_jca_mark": self.mark, "_jca_skip": self.skip}

    def run_path(self, original):
        def run_path(path, init_globals=None, run_name=None):
            path = Path(path)
            if path.suffix != ".py":
                return original(str(path), init_globals, run_name)
            name = run_name or "<run_path>"
            module = types.ModuleType(name)
            module.__dict__.update(init_globals or {})
            module.__dict__.update(__file__=str(path), __builtins__=builtins, **self.hooks())
            saved = sys.modules.get(name)
            sys.modules[name] = module
            try:
                exec(_compile(path), module.__dict__)
            finally:
                if saved is None:
                    del sys.modules[name]
                else:
                    sys.modules[name] = saved
            return dict(module.__dict__)
        return run_path

    def run(self, main):
        global _replay
        _replay = self
        subprocess.run = self.subprocess_run(subprocess.run)
        runpy.run_path = self.run_path(runpy.run_path)
        main.__dict__.update(self.hooks())
        stopped = None
        try:
            exec(_compile(self.driver), main.__dict__)
        except SystemExit as exit:
            if exit.code not in (None, 0):
                stopped = exit
        except Exception as error:
            stopped = error
        listed = self.programs + ([self.unattributed] if self.unattributed.differences else [])
        if self.launch_failure is not None:
            raise self.launch_failure
        if stopped is not None and not any(p.differences for p in listed):
            raise stopped
        sys.exit(self.report(listed, stopped))

    def report(self, listed, stopped):
        expected = f"revision {self.revision}" if self.revision else "the revision the note leaves unnamed"
        sys.stdout.flush()
        print(f"Behaviour of {self.driver.name} against {self.actual}, per program "
              f"(the note describes {expected}):")
        for program in listed:
            status = "differs" if program.differences else "same"
            print(f"  {status:7} {program.seconds:8.1f} s  {program.label}")
            for difference in program.differences:
                print(f"            {difference}")
            if program.unfinished:
                print(f"            then left unfinished: {', '.join(program.unfinished)}")
        differing = sum(1 for p in self.programs if p.differences)
        total = sum(p.seconds for p in self.programs)
        line = (f"{SUMMARY_PREFIX} {self.driver.name}: {len(self.programs)} programs, "
                f"{differing} with behaviour that differs from {expected}, "
                f"{total:.1f} s in the compiler")
        if self.unattributed.differences:
            line += f"; {len(self.unattributed.differences)} differences under no program"
        unfinished = sum(len(p.unfinished) for p in listed)
        if unfinished:
            line += f"; {unfinished} statements left unfinished after a difference"
        if self.skipped:
            count = sum(len(cases) for cases, _ in self.skipped)
            named = ", ".join(f"{' and '.join(cases)} ({reason})" for cases, reason in self.skipped)
            line += f"; {count} programs skipped: {named}"
        if stopped is not None:
            line += f"; stopped: {_one_line(f'{type(stopped).__name__}: {stopped}', 200)}"
        print(line, flush=True)
        return 0
