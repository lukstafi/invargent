"""Replay a driver against a compiler other than the one its note describes.

Every driver that takes an InvarGenT executable calls `guard` before its own
imports, naming the revision its note describes:

    import replay_support
    replay_support.guard(__name__, __file__, revision="41750f0", compiler="positional")

Run as recorded, a driver ignores the guard and stops at the first expectation
that fails. With JCA_COMPILER_REVISION set to the revision of the executable
under test, a driver whose note names another revision (or none) runs in
report mode instead. Report mode loads the driver, and the siblings it loads
with `runpy.run_path`, from their source with two changes made in memory:

- Each compiler run, recognised as a subprocess whose arguments name a `.gadt`
  file, is one program. Its time is measured. A run that gives no answer within
  the driver's time limit counts as a difference, and the driver gets an empty
  result with exit status -9.
- A failed `assert` after a compiler run is a difference of the latest program
  in the same thread, and the driver goes on to the next statement. So is a
  subprocess that exits non-zero where the driver passed `check=True`.
- Any other exception raised after a compiler run is a difference of that
  program too. The driver abandons the smallest statement, or `for` iteration,
  during which that program was compiled, and goes on after it. Once a program
  differs, an exception that follows it (say, from a variable the abandoned
  statement left unset) abandons just the statement that raised it, and is
  counted rather than listed. Statements
  inside a driver's own `try` are left alone, so its handlers still see their
  exceptions.

At the end the driver prints each program with its time and its differences,
then one line starting `replay:`, and exits 0.

Report mode does not hide what cannot be a compiler's doing. A failed
assertion before the driver's first compiler run, and an exception raised
while the latest program meets every expectation, propagate as usual. If one
escapes the driver while the latest program has a difference, the summary line
says where the driver stopped; otherwise the driver fails as it would without
report mode.

The `compiler` argument is data for replay-all.py: "positional" when the
executable is the first positional argument, otherwise the option that takes
it. With JCA_SAVE_PROGRAMS set to a directory, report mode also copies each
compiled program there with its options, for timing and bisection without the
driver.
"""
import ast
import builtins
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
import threading
import time
import types

REVISION_VARIABLE = "JCA_COMPILER_REVISION"
SAVE_VARIABLE = "JCA_SAVE_PROGRAMS"
SUMMARY_PREFIX = "replay:"

_active = False


def same_revision(expected, actual):
    """Abbreviated and full hashes of one commit match."""
    if not expected or not actual:
        return False
    n = min(len(expected), len(actual))
    return n >= 7 and expected[:n].lower() == actual[:n].lower()


def guard(name, file, *, revision, compiler):
    if name != "__main__" or _active:
        return
    actual = os.environ.get(REVISION_VARIABLE)
    if not actual or same_revision(revision, actual):
        return
    _Replay(Path(file), revision, actual).run(sys.modules["__main__"])


class _Program:
    def __init__(self, index, label):
        self.index = index
        self.label = label
        self.seconds = 0.0
        self.differences = []
        self.later_errors = 0


def _call(name, *args):
    return ast.Call(ast.Name(name, ast.Load()), list(args), [])


class _Recover(ast.NodeTransformer):
    """Rewrite asserts as recorded checks, and let a statement that compiled a program fail alone.

    `assert test, msg` becomes `if not test: _jca_failed(msg, line, file)`.
    A simple statement that calls a function, and the body of every `for` loop, run as

        _jca_mN = _jca_mark()
        try: <statement or body>
        except Exception as _jca_e: _jca_skip(_jca_e, _jca_mN)   (then `continue` in a loop)

    where `_jca_skip` re-raises unless this thread compiled a program since the
    mark, or the latest program it compiled already differs.
    """
    SIMPLE = (ast.Expr, ast.Assign, ast.AugAssign, ast.AnnAssign, ast.Return)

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
        node.body = [self.visit(s) for s in node.body]
        node.body = [s for item in node.body for s in (item if isinstance(item, list) else [item])]
        self.in_try -= 1
        for field in ("handlers", "orelse", "finalbody"):
            setattr(node, field, [self.visit(x) for x in getattr(node, field)])
        for field in ("orelse", "finalbody"):
            setattr(node, field, [s for item in getattr(node, field)
                                  for s in (item if isinstance(item, list) else [item])])
        return node

    visit_TryStar = visit_Try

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

    # Not `while`: abandoning an iteration could skip the step that ends the loop.
    visit_For = visit_AsyncFor = visit_loop

    def generic_visit(self, node):
        super().generic_visit(node)
        if (isinstance(node, self.SIMPLE) and not self.in_try
                and any(isinstance(n, ast.Call) for n in ast.walk(node))
                and not any(isinstance(n, (ast.Yield, ast.YieldFrom, ast.Await))
                            for n in ast.walk(node))):
            return self.protect([node], node)
        return node


def _compile(path):
    tree = _Recover(path.name).visit(ast.parse(path.read_text(encoding="utf-8"), str(path)))
    return compile(ast.fix_missing_locations(tree), str(path), "exec")


def _program_file(args):
    if not isinstance(args, (list, tuple)) or not args:
        return None
    if Path(str(args[0])).name.startswith("ocaml"):
        return None
    files = [a for a in args[1:] if str(a).endswith(".gadt")]
    return Path(str(files[-1])) if files else None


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
    def __init__(self, driver, revision, actual):
        self.driver = driver
        self.revision = revision
        self.actual = actual
        self.programs = []
        self.lock = threading.Lock()
        self.local = threading.local()
        self.latest = None
        save = os.environ.get(SAVE_VARIABLE)
        self.save = Path(save) if save else None

    # The program a difference belongs to: this thread's latest, else any thread's.
    def current(self):
        return getattr(self.local, "program", None) or self.latest

    def record(self, text):
        program = self.current()
        with self.lock:
            program.differences.append(_one_line(text))

    def failed(self, detail, line, file):
        where = f"{file}:{line}"
        if self.current() is None:
            raise AssertionError(f"{where}: {detail}" if detail is not None else where)
        self.record(f"{where}: {detail!r}" if detail is not None else f"{where}: assertion failed")

    def mark(self):
        return getattr(self.local, "count", 0)

    def skip(self, error, mark):
        program = getattr(self.local, "program", None)
        if self.mark() <= mark:
            if not (program and program.differences):
                raise error
            with self.lock:
                program.later_errors += 1
            return
        frame = error.__traceback__
        where = None
        while frame is not None:
            if Path(frame.tb_frame.f_code.co_filename).parent == self.driver.parent:
                where = f"{Path(frame.tb_frame.f_code.co_filename).name}:{frame.tb_lineno}"
            frame = frame.tb_next
        self.record(f"{where or self.driver.name}: {type(error).__name__}: {error}")

    def subprocess_run(self, original):
        def run(args, *rest, **kwargs):
            source = _program_file(args)
            check = kwargs.pop("check", False)
            if source is None:
                result = original(args, *rest, **kwargs)
                if check and result.returncode != 0:
                    if self.current() is None:
                        raise subprocess.CalledProcessError(result.returncode, args,
                                                            result.stdout, result.stderr)
                    self.record(f"{Path(str(args[0])).name} exited with {result.returncode}")
                return result
            options = " ".join(str(a) for a in args[1:] if Path(str(a)) != source)
            with self.lock:
                program = _Program(len(self.programs) + 1, f"{source.stem} {options}".strip())
                self.programs.append(program)
                self.latest = program
            self.local.program = program
            self.local.count = self.mark() + 1
            if self.save:
                self.save.mkdir(parents=True, exist_ok=True)
                stem = f"{self.driver.stem}-{program.index:03d}-{source.stem}"
                shutil.copyfile(source, self.save / (stem + ".gadt"))
                (self.save / (stem + ".args")).write_text(options + "\n", encoding="utf-8")
            start = time.monotonic()
            try:
                result = original(args, *rest, **kwargs)
            except subprocess.TimeoutExpired as timeout:
                self.record(f"no answer within {timeout.timeout:g} s")
                result = subprocess.CompletedProcess(
                    args, -9, _empty_output(kwargs.get("stdout"), kwargs),
                    _empty_output(kwargs.get("stderr"), kwargs))
            finally:
                program.seconds = time.monotonic() - start
            if check and result.returncode != 0:
                self.record(f"the compiler exited with {result.returncode}")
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
        global _active
        _active = True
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
        if stopped is not None:
            program = self.current()
            if program is None or not program.differences:
                raise stopped
        sys.exit(self.report(stopped))

    def report(self, stopped):
        expected = f"revision {self.revision}" if self.revision else "the revision the note leaves unnamed"
        differing = [p for p in self.programs if p.differences]
        sys.stdout.flush()
        print(f"Behaviour of {self.driver.name} against {self.actual}, per program "
              f"(the note describes {expected}):")
        for program in self.programs:
            status = "differs" if program.differences else "same"
            print(f"  {status:7} {program.seconds:8.1f} s  {program.label}")
            for difference in program.differences:
                print(f"            {difference}")
            if program.later_errors:
                print(f"            and {program.later_errors} later errors in the statements left unfinished")
        total = sum(p.seconds for p in self.programs)
        line = (f"{SUMMARY_PREFIX} {self.driver.name}: {len(self.programs)} programs, "
                f"{len(differing)} with behaviour that differs from {expected}, "
                f"{total:.1f} s in the compiler")
        if stopped is not None:
            reason = _one_line(f"{type(stopped).__name__}: {stopped}", 200)
            line += f"; stopped after {self.current().label}: {reason}"
        print(line, flush=True)
        return 0
