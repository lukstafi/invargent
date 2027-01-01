#!/usr/bin/env python3
"""Unit tests for tools/diff_hole_reports.py and tools/hole_programs.ml.

They need `ocaml`. The compilers are scripts, so no test needs InvarGenT."""

import contextlib
import io
import os
from pathlib import Path
import sys
import tempfile
import unittest
from unittest import mock

sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import diff_hole_reports as dhr  # noqa: E402

# Reports each hole with the fields REPORT, refuses a program that holds "0" at
# its hole, and takes a program only when it has a definition.
COMPILER = f"""#!{sys.executable}
import json, sys
with open(sys.argv[-1], "rb") as program:
    text = program.read()
if b"=  0 " in text:
    print('File "p.gadt", line 1, characters 8-9:\\nContradiction in type: Type mismatch')
    sys.exit(2)
if b"let " not in text:
    sys.exit("Syntax error")
at = [i for i in range(len(text)) if text[i:i + 1] == b"?"]
if at:
    print(json.dumps({{"holes": [
        {{"start": {{"offset": i, "line": 1, "col": i}}, "end": {{"offset": i + 1}},
          "status": "goal", **REPORT}} for i in at]}}))
    print("InvarGenT: 1 typed hole; the program is incomplete", file=sys.stderr)
    sys.exit(1)
"""


class DiffHoleReportsTest(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)

    def source(self, text):
        path = self.root / "Test.ml"
        path.write_bytes(text.encode(**dhr.RAW))
        return path

    def compiler(self, name, goal, **fields):
        path = self.root / name
        path.write_text(COMPILER.replace("REPORT", repr({"goal": goal, **fields})),
                        encoding="utf-8")
        path.chmod(0o755)
        return str(path)

    def compare(self, base, new, text, *options):
        with contextlib.redirect_stdout(io.StringIO()) as out:
            status = dhr.main([base, new, "--source", str(self.source(text)), "--verbose",
                               *options])
        return status, out.getvalue()

    def test_strings_are_read_as_ocaml_reads_them(self):
        path = self.source(r'''
(* "in a comment ?" *)
let quote = '"' and header = "datatype T\n"
let named = header ^ {q|let f = "|}" ?|q}
let () = check "let \"g\" = \
                ?" [header ^ "let h = ?" ^ unknown ^ "tail ?"; "no hole"]
''')
        self.assertEqual(dhr.hole_strings(path), [
            'let f = "|}" ?', 'let "g" = ?', "let h = ?", "tail ?"])

    def test_a_name_stands_for_its_last_string(self):
        path = self.source('let a = "x "\nlet b = a ^ "y "\nlet a = "z "\n'
                           'let p = b ^ a ^ "?"\nlet () = f (p ^ "!")\n')
        self.assertEqual(dhr.hole_strings(path), ["x y z ?", "x y z ?!"])

    def test_a_string_keeps_its_nul_bytes_and_newlines(self):
        path = self.source('let p = "let f = (* \\000 *) ?"\nlet q = "12\\n?\\n"\n')
        self.assertEqual(dhr.hole_strings(path), ["let f = (* \0 *) ?", "12\n?\n"])

    def test_a_malformed_source_is_an_error(self):
        with self.assertRaises(dhr.ToolError):
            dhr.hole_strings(self.source('let a = "?'))

    def test_equal_reports_exit_0(self):
        base = self.compiler("base", "Bool")
        status, out = self.compare(base, base, 'let p = "let f = ?"')
        self.assertEqual(status, 0, out)
        self.assertEqual(out, "0 of 1 programs differ; 0 strings with a `?` gave no program; "
                              "0 use an undefined name\n")

    def test_a_changed_report_is_filled(self):
        base, new = self.compiler("base", "Bool"), self.compiler("new", "Integer n")
        status, out = self.compare(base, new, 'let p = "let é = ?"')
        self.assertEqual(status, 1, out)
        self.assertIn('base: {"goal": "Bool"}', out)
        self.assertIn('new:  {"goal": "Integer n"}', out)
        self.assertIn("   0: refused: Contradiction in type: Type mismatch\n", out)
        self.assertIn("   True: type-checks\n", out)

    def test_every_source_is_read(self):
        base, new = self.compiler("base", "Bool"), self.compiler("new", "Integer n")
        sources = [self.root / "One.ml", self.root / "Two.ml"]
        sources[0].write_text('let p = "let f = ?" let q = "let "', encoding="utf-8")
        # The name `q` of the first file means nothing here.
        sources[1].write_text('let r = q ^ "let g = ?"', encoding="utf-8")
        named = [arg for path in sources for arg in ("--source", str(path))]
        for options, defaults in ((named, []), ([], sources)):
            with self.subTest(options=options), \
                 mock.patch.object(dhr, "SOURCES", defaults), \
                 contextlib.redirect_stdout(io.StringIO()) as out:
                self.assertEqual(dhr.main([base, new, *options]), 1)
                self.assertIn("let f = ?\n", out.getvalue())
                self.assertIn("\nlet g = ?\n", out.getvalue())
                self.assertIn("2 of 2 programs differ", out.getvalue())

    def test_the_prelude_is_the_first_one_of_its_source(self):
        path = self.source('(* let prelude = "?" *)\nlet prelude = {|external zero : Int\n|}\n'
                           'let test () = let prelude = "other" in prelude ^ "?"')
        self.assertEqual(dhr.read_prelude(path), "external zero : Int\n" + dhr.MORE_PRELUDE)
        last = Path(self.source('let prelude = "a"').rename(self.root / "last.ml"))
        self.assertEqual(dhr.read_prelude(last), "a" + dhr.MORE_PRELUDE)
        for text in ('let p = ""', 'let prelude = "a" ^ b let prelude = "c"',
                     'let prelude = header let prelude = "c"'):
            with self.subTest(text=text), self.assertRaises(dhr.ToolError):
                dhr.read_prelude(Path(self.source(text).rename(self.root / f"{len(text)}.ml")))

    def test_a_program_can_use_the_names_of_the_suites_prelude(self):
        for name in ("signed", "neg", "below", "four", "need_pos"):
            self.assertIn(f"external let {name} : ", dhr.read_prelude())

    def test_the_default_sources_exist(self):
        self.assertEqual([path.name for path in dhr.SOURCES if path.is_file()],
                         ["InvarGenTTest.ml", "HoleFillTest.ml"])

    def test_a_refusal_beside_a_note_is_tried_with_dead_code(self):
        def refuses(name, unless, **fields):
            return self.change(self.compiler(name, "Integer n", **fields),
                               'if b"=  0 " in text:', f'if b"=  0 " in text{unless}:')
        base = self.compiler("base", "arm", status="unavailable")
        allowed = " and '-allow_dead_code' not in sys.argv"
        for unless, fields, accepted in (
                (allowed, {"incomplete": "arm unreachable"}, True),
                ("", {"incomplete": "arm unreachable"}, False),  # The report lost a requirement.
                (allowed, {"incomplete": "can ask more of its inputs"}, False),
                (allowed, {}, False)):
            with self.subTest(unless=unless, fields=fields):
                new = refuses("new", unless, **fields)
                status, out = self.compare(base, new, 'let p = "let f = ?"')
                self.assertEqual(status, 1, out)
                self.assertIn("   0: refused: Contradiction in type: Type mismatch"
                              + (" (type-checks with -allow_dead_code)" if accepted else "") + "\n", out)
                self.assertIn("   True: type-checks\n", out)
        # A note of BASE says nothing of what NEW refuses.
        noted = refuses("noted", allowed, incomplete="arm unreachable")
        status, out = self.compare(noted, refuses("new", allowed), 'let p = "let f = ?"')
        self.assertEqual(status, 1, out)
        self.assertNotIn("-allow_dead_code", out)

    def test_a_fragment_is_read_as_a_definition(self):
        base, new = self.compiler("base", "Bool"), self.compiler("new", "Int")
        status, out = self.compare(base, new, 'let p = "= ?" let q = "%d ?"')
        self.assertEqual(status, 1, out)
        self.assertIn("2 of 2 programs differ", out)

    def test_a_guard_that_loses_its_mark_is_not_filled(self):
        base = self.compiler("base", "Bool", guard={"kind": "if"})
        new = self.compiler("new", "Bool", status="unavailable")
        for pair in ((base, new), (new, base)):
            status, out = self.compare(*pair, 'let p = "let f = ?"')
            self.assertEqual(status, 1, out)
            self.assertNotIn("True:", out)

    def guarded(self, name, *edits, stop=None):
        """A compiler that suggests the guard edits[i] for the i-th hole. It runs
        `stop` in place of its answer when no hole is left."""
        compiler = self.compiler(name, "()", guard={"kind": "if", "replacement": None})
        self.change(compiler, "print(json.dumps({", f"""reports = {{"holes": [
        {{"start": {{"offset": i, "line": 1, "col": i}}, "end": {{"offset": i + 1}},
          "status": "goal", "guard": {{"replacement": edit and {{
              "start": {{"offset": i}}, "end": {{"offset": i + 1}}, "text": edit}}}}}}
        for i, edit in zip(at, {edits!r})]}}
    print(json.dumps(reports) if True else json.dumps({{""")
        return self.change(compiler, "if at:", f"if not at:\n    {stop}\nif at:") if stop else compiler

    def test_the_edit_of_each_guard_report_is_applied(self):
        program = 'let p = "let é x = if ? then need_pos x else ()"'
        # NEW takes one of the two spliced programs, refuses the other, and stops
        # on any other text. BASE stops on both.
        answers = """if text.endswith("let é x = if é <= x then need_pos x else ()\\n".encode()):
        print("Contradiction in type: Type mismatch"); sys.exit(2)
    if not text.endswith("let é x = if 1 <= x then need_pos x else ()\\n".encode()):
        sys.exit("another program")"""
        base = self.guarded("base", "1 <= x", stop="sys.exit('inferred by BASE')")
        base_withheld = self.guarded("base_withheld", None, stop="sys.exit('inferred by BASE')")
        new = self.guarded("new", "é <= x", stop=answers)
        new_withheld = self.guarded("new_withheld", None, stop=answers)
        accepted = "base edit `1 <= x`: type-checks"
        refused = "new edit `é <= x`: refused: Contradiction in type: Type mismatch"
        for pair, lines in (((base, new), [accepted, refused]),
                            ((base, new_withheld), [accepted]),
                            ((base_withheld, new), [refused])):
            with self.subTest(lines=lines):
                status, out = self.compare(*pair, program)
                self.assertEqual(status, 1, out)
                self.assertEqual([line.strip() for line in out.splitlines() if " edit " in line], lines)
                self.assertNotIn("not filled", out)
                self.assertNotIn("True:", out)

    def tally(self, out):
        """The lines between the last program and the last line."""
        lines = out.splitlines()
        first = next(i for i, line in enumerate(lines)
                     if line.startswith((dhr.FILLED, "Guard edits", "Holes not filled")))
        return lines[first:-1]

    def test_a_tally_counts_the_fillings(self):
        base = self.compiler("base", "Bool")
        new = self.change(self.compiler("new", "Integer n"), 'if b"let " not in text:',
                          """if b"g =  4 " in text:
    sys.exit("a limit")
if b"let " not in text:""")
        text = 'let p = "let f = ?" let q = "let g = ?"'
        for options in ((), ("--check",)):
            with self.subTest(options=options):
                status, out = self.compare(base, new, text, *options)
                self.assertEqual(status, 1, out)
                self.assertIn(f"{'=== program 1 ':=<72}\nlet f = ?\n", out)
                self.assertIn(f"{'=== program 2 ':=<72}\nlet g = ?\n", out)
                self.assertEqual(self.tally(out)[:4], [
                    "Fillings: 14 tried, 11 type-check, 2 refused, 1 without a verdict",
                    "  refused in programs 1, 2",
                    "  without a verdict in program 2",
                    "  A refusal can agree with the report. It contradicts only a report that "
                    "admits the filling."], out)
                self.assertRegex(out.splitlines()[-1], r"^\d of \d programs differ; ")

    def test_the_tally_keeps_apart_the_retries_with_dead_code(self):
        # 0 is refused and 4 stops without a verdict, each only in the first try. () is
        # refused in both.
        new = self.change(self.compiler("new", "Integer n", incomplete="arm unreachable"),
                          'if b"=  0 " in text:', """first = "-allow_dead_code" not in sys.argv
if first and b"=  4 " in text:
    sys.exit("a limit")
if first and b"=  0 " in text or b"=  () " in text:""")
        _, out = self.compare(self.compiler("base", "Bool"), new, 'let p = "let f = ?"')
        self.assertEqual(self.tally(out)[:5], [
            "Fillings: 7 tried, 4 type-check, 2 refused, 1 without a verdict",
            "  refused in program 1",
            "    1 of them type-check when tried again with -allow_dead_code, in program 1",
            "  without a verdict in program 1",
            "    1 of them type-check when tried again with -allow_dead_code, in program 1"], out)

    def test_the_tally_does_not_excuse_a_refused_edit(self):
        # Each report suggests its edit, so its refusal never agrees with it.
        new = self.guarded("new", "2 <= x", stop="""if b"2 <= x" in text:
        print("Contradiction in type: Type mismatch"); sys.exit(2)""")
        program = 'let p = "let f x = if ? then need_pos x else ()"'
        _, out = self.compare(self.guarded("base", "1 <= x"), new, program)
        self.assertEqual(self.tally(out), [
            "Guard edits that NEW suggests: 1 tried, 0 type-check, 1 refused, 0 without a verdict",
            "  refused in program 1",
            "Guard edits that only BASE suggests: 1 tried, 1 type-check, 0 refused, 0 without a verdict"],
            out)

    def test_the_tally_counts_the_holes_that_are_not_filled(self):
        base = self.compiler("base", None, status="unreached")
        new = self.compiler("new", None, status="unsolved")
        _, out = self.compare(base, new, 'let p = "let f = ? ?" let q = "let g = ?"')
        self.assertEqual(self.tally(out), ["Holes not filled: 3, in programs 1, 2"], out)

    def test_an_edit_on_which_both_reports_agree_is_applied_once(self):
        base = self.guarded("base", "1 <= x")
        new = self.change(self.guarded("new", "1 <= x"), '"status": "goal", "guard"',
                          '"status": "goal", "requires": ["1 ≤ n"], "guard"')
        status, out = self.compare(base, new, 'let p = "let f x = if ? then need_pos x else ()"')
        self.assertEqual(status, 1, out)
        self.assertIn("   base and new edit `1 <= x`: type-checks\n", out)
        self.assertEqual(out.count(" edit "), 1)
        # NEW suggests it too, so a refusal would speak against NEW's report.
        self.assertEqual(self.tally(out), [
            "Guard edits that NEW suggests: 1 tried, 1 type-check, 0 refused, 0 without a verdict"], out)

    def test_an_edit_is_applied_beside_another_hole(self):
        base, new = self.guarded("base", "1 <= x", None), self.guarded("new", "2 <= x", None)
        status, out = self.compare(base, new, 'let p = "let f x = if ? then need_pos x else ?"')
        self.assertEqual(status, 1, out)
        self.assertIn("   base edit `1 <= x`: type-checks\n   new edit `2 <= x`: type-checks\n", out)

    def test_only_a_type_error_refuses_an_edit(self):
        def says(*lines, status=2):
            return f"print({chr(10).join(lines)!r}); sys.exit({status})"
        at = 'File "p.gadt", line 1, characters 8-9:'
        hint = "Perhaps increase the -num_abduction_timeout parameter."
        for number, (stop, answer) in enumerate((
                (says(at, "Contradiction in type: Type mismatch", hint),
                 "refused: Contradiction in type: Type mismatch"),
                (says(at, "No answer in number: numerical abduction failed"),
                 "refused: No answer in number: numerical abduction failed"),
                (says(at, "The written type of limit is a contract, and the inferred type needs more:"),
                 "refused: The written type of limit is a contract, and the inferred type needs more:"),
                (says(at, "The written type of f is a contract, and the check could not decide"),
                 "no verdict: The written type of f is a contract, and the check could not decide"),
                (says(at, "No answer in number: numerical abduction failed", hint),
                 "no verdict: No answer in number: numerical abduction failed"),
                (says(at, "No answer in num: Could not witness satisfiability of numeric precondition"),
                 "no verdict: No answer in num: Could not witness satisfiability of numeric precondition"),
                (says(at, "Contradiction in num: Unsatisfiable integer precondition"),
                 "refused: Contradiction in num: Unsatisfiable integer precondition"),
                (says(at, "Contradiction in type: term abduction failed"),
                 "no verdict: Contradiction in type: term abduction failed"),
                (says(at, "No answer in type: Answers do not converge"),
                 "no verdict: No answer in type: Answers do not converge"),
                (says("", "numerical solving exceeded its enumeration limit"),
                 "no verdict: numerical solving exceeded its enumeration limit"),
                (says(at, "Syntax error"), "no verdict: Syntax error"),
                (says(at, "Contradiction in type: Type mismatch", status=3),
                 "no verdict: Contradiction in type: Type mismatch"),
                ("import time; time.sleep(60)", "no verdict: no answer in 2.0 s"),
                ("os.abort()", "no verdict: exit status -6"))):
            with self.subTest(answer=answer):
                new = self.guarded(f"new{number}", "1 <= x", stop=stop)
                self.change(new, "import json, sys", "import json, os, sys")
                accepted, error = dhr.verdict(new, "let f x = if 1 <= x then x else ()",
                                              2.0 if "sleep" in stop else 20)
                self.assertEqual(f"{ {False: 'refused', None: 'no verdict'}[accepted]}: {error}", answer)
        # The report shows the verdict of NEW.
        status, out = self.compare(self.guarded("base", None), new,
                                   'let p = "let f x = if ? then need_pos x else ()"')
        self.assertEqual(status, 1, out)
        self.assertIn("   new edit `1 <= x`: no verdict: exit status -6\n", out)

    def test_the_messages_that_refuse_are_the_compilers(self):
        sources = "".join(path.read_text(encoding="utf-8") for folder in ("src", "src/search")
                          for path in (dhr.ROOT / folder).glob("*.ml") if not path.stem.endswith("Test"))
        self.assertEqual([m for m in (*dhr.ERRORS, dhr.ABDUCTION) if f'"{m}' not in sources], [])

    def test_a_hole_of_unknown_kind_is_not_filled(self):
        for before, after in ((("caller_dep", "unavailable"), ("later use", "unavailable")),
                              ((None, "unreached"), (None, "unsolved"))):
            base = self.compiler("base", before[0], status=before[1])
            new = self.compiler("new", after[0], status=after[1])
            with self.subTest(after=after):
                status, out = self.compare(base, new, 'let p = "let f = match b with ?"')
                self.assertEqual(status, 1, out)
                self.assertIn("   not filled\n", out)
                self.assertNotIn("True:", out)

    # The definition of `h` hides what the `else` branch gives, so the compiler
    # claims that the hole needs no guard only when the checker is on.
    GUARD_PROGRAM = ("let p = {|external need_pos : ∀i[1 ≤ i]. Integer i → ()\n"
                     "let f x = if ? then () else (let rec h j = () in h x)|}")

    def change(self, compiler, old, new):
        path = Path(compiler)
        text = path.read_text()
        self.assertEqual(text.count(old), 1, old)
        path.write_text(text.replace(old, new), encoding="utf-8")
        return compiler

    def test_a_claim_made_with_the_checker_on_is_compared_under_check(self):
        base = self.compiler("base", "Bool", guard={"status": "undecided"})
        claims = self.change(
            self.compiler("claims", "Bool", guard={"status": "undecided"}), "'undecided'",
            "'undecided' if '-no_check' in sys.argv else 'no_guard_needed'")
        status, out = self.compare(base, claims, self.GUARD_PROGRAM)
        self.assertEqual(status, 0, out)
        for pair, side in (((base, claims), "new: "), ((claims, base), "base:")):
            with self.subTest(claims=side):
                status, out = self.compare(*pair, self.GUARD_PROGRAM, "--check")
                self.assertEqual(status, 1, out)
                self.assertIn(side + ' {"guard": {"status": "no_guard_needed"}}', out)

    def test_check_names_a_compiler_whose_checker_does_not_work(self):
        works = self.compiler("works", "Bool")
        # Like InvarGenT without z3, it refuses only a program without holes.
        fails = self.change(
            self.compiler("fails", "Bool"), "at = [",
            "if b'?' not in text and '-no_check' not in sys.argv:\n"
            "    print('\\nChecker: no solver')\n    sys.exit(2)\nat = [")
        for pair, name in (((fails, works), "BASE"), ((works, fails), "NEW")):
            with self.subTest(fails=name), \
                 contextlib.redirect_stderr(io.StringIO()) as err:
                status, out = self.compare(*pair, self.GUARD_PROGRAM, "--check")
                self.assertEqual(status, 2, out)
                self.assertEqual(err.getvalue(), f"diff_hole_reports: {name} fails the checker's "
                                                 "probe: Checker: no solver\n")
                status, out = self.compare(*pair, self.GUARD_PROGRAM)
                self.assertEqual(status, 0, out)

    def test_fillings_are_not_checked(self):
        base = self.compiler("base", "Bool")
        new = self.change(
            self.compiler("new", "Int"), "at = [",
            f"if b'?' not in text and text.strip() != {dhr.PROBE.encode()!r} "
            "and '-no_check' not in sys.argv: sys.exit('checked')\nat = [")
        status, out = self.compare(base, new, 'let p = "let f = ?"', "--check")
        self.assertEqual(status, 1, out)
        self.assertIn("   True: type-checks\n", out)

    def test_a_filling_stays_apart_from_its_neighbours(self):
        for program, filled in (("let f = g?", "let f = g True "), ("let f = x-?", "let f = x- 4 "),
                                ("let f = (?)y", "let f = ( 0 )y")):
            at = program.index("?")
            hole = {"start": {"offset": at}, "end": {"offset": at + 1}}
            with self.subTest(program=program):
                self.assertEqual(dhr.fill(program, hole, filled.split(" ")[-2]), filled)

    def test_a_difference_after_the_prelude_only_is_shown(self):
        # Alone, the program has the same reports from both compilers.
        text = 'let p = "let g = ?\\nlet h = positive ?"'
        base = self.compiler("base", "Bool")
        for name, goal in (("old", "Bool"), ("new", "Integer n")):
            path = self.root / name
            path.write_text(Path(base).read_text().replace("'Bool'", (
                f"({goal!r} if b'external' in text else None), "
                "'any_type': b'external' in text")), encoding="utf-8")
            path.chmod(0o755)
        status, out = self.compare(str(self.root / "old"), str(self.root / "new"), text)
        self.assertEqual(status, 1, out)
        self.assertIn('new:  {"goal": "Integer n"}', out)

    def test_unsolved_reports_are_compared(self):
        base = self.compiler("base", None, status="unsolved")
        for new, expected in ((base, 0), (self.compiler("new", "x", status="unsolved"), 1)):
            status, out = self.compare(base, new, 'let p = "let f = ?"')
            self.assertEqual(status, expected, out)
            self.assertIn(f"{expected} of 1 programs differ", out)

    def test_a_string_that_only_undefined_names_keep_unsolved_is_counted_apart(self):
        def names(name, goal, condition):
            """A compiler that finds an undefined name when `condition` holds."""
            return self.change(self.compiler(name, goal), "if at:", f"""if at and {condition}:
    print(json.dumps({{"holes": [{{"start": {{"offset": i, "line": 1, "col": i}},
        "end": {{"offset": i + 1}}, "status": "unsolved"}} for i in at]}}))
    print('InvarGenT: 1 typed hole;\\nFile "p.gadt", line 1, characters 0-1:\\n'
          'Undefined variable nowhere', file=sys.stderr)
    sys.exit(2)
if at:""")
        text = 'let p = "let f = nowhere ?"'
        never, always = names("never", "Bool", "False"), names("always", "Bool", "True")
        status, out = self.compare(always, always, text)
        self.assertEqual(status, 2, out)
        self.assertIn("undefined name: 'let f = nowhere ?': Undefined variable nowhere\n", out)
        self.assertIn("0 of 0 programs differ; 0 strings with a `?` gave no program; "
                      "1 use an undefined name\n", out)
        # A new definition or a new name in the prelude lets one compiler solve it.
        for pair in ((always, never), (never, always)):
            status, out = self.compare(*pair, text)
            self.assertEqual(status, 1, out)
            self.assertIn("1 of 1 programs differ", out)
        # One reading that is solved shows that the reports are the same.
        alone = names("alone", "Bool", "b'external' not in text")
        status, out = self.compare(alone, alone, text)
        self.assertEqual(status, 0, out)
        self.assertIn("0 of 1 programs differ; 0 strings with a `?` gave no program; "
                      "0 use an undefined name\n", out)
        # So does a hole that is solved beside the name.
        partly = self.change(names("partly", "Bool", "True"), '"status": "unsolved"',
                             '"status": "goal" if i == at[0] else "unsolved"')
        status, out = self.compare(partly, partly, 'let p = "let f = ? let g = nowhere ?"')
        self.assertEqual(status, 0, out)
        self.assertIn("0 of 1 programs differ", out)

    def test_bytes_that_are_not_utf_8_reach_the_compiler(self):
        text = 'let p = "let f = (* \udce9 *) ?"'
        self.assertEqual(dhr.hole_strings(self.source(text)), ["let f = (* \udce9 *) ?"])
        base, new = self.compiler("base", "Bool"), self.root / "new"
        new.write_text(Path(base).read_text().replace(
            "at = [", "if b'\\xe9' not in text: sys.exit('changed')\nat = [", 1))
        new.chmod(0o755)
        status, out = self.compare(base, str(new), text)
        self.assertEqual(status, 0, out)
        status, out = self.compare(base, self.compiler("other", "Int"), text)
        self.assertEqual(status, 1, out)
        self.assertIn("let f = (* \\xe9 *) ?", out)

    def test_strings_without_a_program_are_counted(self):
        broken = self.root / "broken"
        broken.write_text("#!/bin/sh\necho 'Syntax error' >&2\nexit 2\n", encoding="utf-8")
        broken.chmod(0o755)
        status, out = self.compare(str(broken), str(broken), 'let p = "what ?"')
        self.assertEqual(status, 2, out)
        self.assertIn("no program: 'what ?'", out)
        self.assertIn("1 strings with a `?` gave no program", out)


if __name__ == "__main__":
    unittest.main()
