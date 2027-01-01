#!/usr/bin/env python3
"""Unit tests for tools/compare_exports.py.

They need `git`. `dune`, z3, `ocamlc` and the compiler are scripts, as in
tools/test_compare_generated.py, so no test needs InvarGenT."""

import contextlib
import io
import os
import sys
import unittest

sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import compare_exports as ce  # noqa: E402
import test_compare_generated as generated  # noqa: E402

DUNE = """#!/bin/sh
mkdir -p _build/default/src
for target; do
  case $target in *.exe) name=$(basename $target .exe); cp $name _build/default/src/$name.exe;; esac
done
"""

# It exports a program as a comment with its options, unless VERDICTS has something
# else for its source.
MAIN = f"""#!{sys.executable}
import os, signal, sys
*options, path = sys.argv[1:]
with open(path, encoding="utf-8", errors="surrogateescape") as program:
    source = program.read().strip()
if any(option not in KNOWN for option in options):
    sys.exit("Main: unknown option '-x'." + {generated.USAGE!r})
export = VERDICTS.get((source, "-full_annot" in options), VERDICTS.get(source, "let x = 1"))
if export == "die":
    os.kill(os.getpid(), signal.SIGKILL)
if export == "refuse":
    sys.exit("No answer in type: a")
# A pair says how many texts `ocamlc` rejects before it accepts one, or that it
# accepts none, or that the compiler prints nothing about it.
rejected, export = export if isinstance(export, tuple) else (0, export)
if "-no_verif" not in options and rejected != "silent":
    command = 'InvarGenT: Command "ocamlc -w -25 -c p.ml" exited with code '
    print((command + "2\\n") * (rejected or 0) + command + ("0" if rejected is not None else "2"))
    if rejected is None:
        sys.exit(2)
with open("p.ml", "w", encoding="utf-8", errors="surrogateescape", newline="") as out:
    out.write(f"(* {{source}} {{' '.join(options)}} *)\\n{{export}}\\n")
"""

LISTING = """program\tin_suite\tin_manifest\tflags\texpected_rejection\tmust_decide
one\tactive\t1\t\t\t0
two\tactive\t1\t-allow_dead_code -full_annot\t#1\t0
"""
OPTIONS = ("-no_check", "-no_verif", "-full_annot", "-allow_dead_code")


class CompareExportsTest(generated.Repository):
    def setUp(self):
        super().setUp()
        self.script("bin/dune", DUNE)
        self.listing(LISTING)
        for name in ("one", "two", "three"):
            self.example(name)

    def listing(self, text, status=0):
        self.script("repo/CheckProgramFlags", f"""#!/bin/sh
[ "$*" = "--list src/FixtureRegistry.ml bench/programs.tsv" ] || exit 9
cat <<'END'
{text}END
exit {status}
""")

    def example(self, name, content=None):
        path = self.repo / "examples" / f"{name}.gadt"
        path.parent.mkdir(exist_ok=True)
        path.write_bytes(content or f"{name}\n".encode())
        return path

    def compiler(self, verdicts=None, known=OPTIONS):
        return self.commit(MAIN.replace("VERDICTS", repr(verdicts or {})).replace("KNOWN", repr(known)))

    def compare(self, base, new, *options):
        return self.tool(ce, base, new, self.root / f"out{self.runs + 1}", *options)

    def test_equal_exports_pass_with_their_options(self):
        status, out = self.compare(self.compiler(), self.compiler({"nothing": "changes"}))
        self.assertEqual(status, 0, out)
        self.assertIn("6 programs: 6 with the same export, 0 lost", out)
        texts = {"/".join(path.parts[-3:-1]): path.read_text(encoding="utf-8").splitlines()[0]
                 for path in self.root.glob("out1/new-*.programs/*/*/p.ml")}
        self.assertEqual(texts, {
            "one/as_written": "(* one -no_check -no_verif *)",
            "one/full_annot": "(* one -no_check -no_verif -full_annot *)",
            "two/as_written": "(* two -no_check -no_verif -allow_dead_code *)",
            "two/full_annot": "(* two -no_check -no_verif -allow_dead_code -full_annot *)",
            "three/as_written": "(* three -no_check -no_verif *)",
            "three/full_annot": "(* three -no_check -no_verif -full_annot *)"})

    def test_a_change_at_one_level_fails(self):
        for annotated, name in ((False, "two/as_written"), (True, "two/full_annot")):
            with self.subTest(name=name):
                status, out = self.compare(self.compiler(), self.compiler({("two", annotated): "let x = 2"}))
                self.assertEqual(status, 1, out)
                self.assertEqual(out.count("\n-- "), 1)
                self.assertIn(f"-- CHANGED {name}: -no_check -no_verif -allow_dead_code", out)
                self.assertIn("\n   --- base\n   +++ new\n   -let x = 1\n   +let x = 2\n", out)

    def test_programs_and_exports_keep_their_bytes(self):
        self.example("one", b"one (* \xff *)\r\n")
        exports = {"two": 'let s = "\udcff\r"'}
        base = self.compiler(exports)
        status, out = self.compare(base, base)
        self.assertEqual(status, 0, out)
        [program] = self.root.glob("out1/new-*.programs/one/as_written/p.gadt")
        self.assertEqual(program.read_bytes(), b"one (* \xff *)\r\n")
        # Text mode would read both of these exports as the same.
        status, out = self.compare(base, self.compiler({"two": 'let s = "\udcff\n"'}),
                                   "--reuse", self.root / "out1")
        self.assertEqual(status, 1, out)
        self.assertIn("base: 6 of 6 results are reused", out)
        self.assertIn('   -let s = "\\xff\\r"\n   +let s = "\\xff\n   +"\n', out)

    def test_a_lost_export_fails(self):
        status, out = self.compare(self.compiler(), self.compiler({"one": "refuse"}))
        self.assertEqual(status, 1, out)
        self.assertIn("-- LOST one/as_written: -no_check -no_verif\n   new: refused: No answer in type: a\n", out)
        self.assertEqual(out.count("-- LOST"), 2)

    def test_an_undecided_export_is_neither_the_same_nor_lost(self):
        status, out = self.compare(self.compiler(), self.compiler({"one": "die"}))
        self.assertEqual(status, 3, out)
        self.assertIn("4 with the same export, 0 lost, 0 with another export, 2 undecided", out)
        self.assertIn("\n2 undecided in the new commit alone (killed by signal 9): "
                      "one/as_written, one/full_annot\n", out)

    def test_an_undecided_export_is_named_when_the_base_refuses_everything(self):
        status, out = self.compare(self.compiler({"one": "refuse"}), self.compiler({"one": "die"}),
                                   "--only", "one")
        self.assertEqual(status, 2, out)
        self.assertIn("\n2 undecided in the new commit alone, and the base refuses them "
                      "(killed by signal 9): one/as_written, one/full_annot\n", out)
        self.assertIn("the base refuses all 2 programs", out)

    def test_a_merge_has_the_programs_of_both_commits(self):
        first = self.compiler()
        self.example("four")
        master = self.compiler()
        self.git("checkout", "-q", "-b", "topic", first)
        self.example("five")
        topic = self.compiler()
        status, out = self.compare(master, topic, "--merge", master)
        self.assertEqual(status, 0, out)
        self.assertIn("10 programs: ", out)
        self.assertNotIn("Not compared", out)

    def test_the_builds_are_dropped_and_the_results_can_be_reused(self):
        commit = self.compiler()
        status, out = self.compare(commit, commit, "--ocamlc", "--drop-builds")
        self.assertEqual(status, 0, out)
        self.assertEqual(sorted(path.name.split(".", 1)[-1] for path in (self.root / "out1").iterdir()),
                         ["build.log", "build.log", "programs", "programs", "results.json", "results.json",
                          "tsv"])
        status, out = self.compare(commit, commit, "--ocamlc", "--reuse", self.root / "out1")
        self.assertEqual(status, 0, out)
        self.assertIn("base: 6 of 6 results are reused", out)
        self.assertIn("new: 6 of 6 results are reused", out)

    def test_an_option_that_the_base_lacks_is_an_error(self):
        status, out = self.compare(self.compiler(known=OPTIONS[:-1]), self.compiler())
        self.assertEqual(status, 2, out)
        self.assertIn("rejects the options of two/as_written", out)

    def test_a_program_with_other_options_is_not_reused(self):
        commit = self.compiler()
        self.assertEqual(self.compare(commit, commit)[0], 0)
        first = self.root / f"out{self.runs}"
        self.listing(LISTING.replace("-allow_dead_code ", ""))
        status, out = self.compare(commit, self.compiler(), "--reuse", first)
        self.assertEqual(status, 0, out)
        self.assertIn("base: 4 of 6 results are reused", out)

    def test_a_listing_that_fails_is_an_error(self):
        self.listing("", status=1)
        commit = self.compiler()
        status, out = self.compare(commit, commit)
        self.assertEqual(status, 2, out)
        self.assertIn("does not list its options", out)
        # An empty listing would drop every option.
        self.listing("")
        commit = self.compiler()
        status, out = self.compare(commit, commit)
        self.assertEqual(status, 2, out)
        self.assertIn("empty fixture listing", out)

    def test_only_the_named_programs_run(self):
        commit = self.compiler()
        status, out = self.compare(commit, commit, "--only", "two", "--only", "three")
        self.assertEqual(status, 0, out)
        self.assertIn("4 programs: 4 with the same export", out)
        status, out = self.compare(commit, commit, "--only", "four")
        self.assertEqual(status, 2, out)
        self.assertIn("has no examples/four.gadt", out)

    def test_the_slices_cover_the_programs_without_overlap(self):
        # `-` sorts before the `.` of a file name, but after no character in "two".
        self.example("two-b")
        commit = self.compiler()
        slices = []
        for part in ("1/3", "2/3", "3/3"):
            status, out = self.compare(commit, commit, "--slice", part)
            self.assertEqual(status, 0, out)
            slices.append(sorted({path.parts[-3] for path in
                                  self.root.glob(f"out{self.runs}/new-*.programs/*/*/p.ml")}))
        self.assertEqual(slices, [["one", "two-b"], ["three"], ["two"]])
        status, out = self.compare(commit, commit, "--slice", "5/5")
        self.assertEqual(status, 2, out)
        self.assertIn("slice 5/5 selects no programs", out)

    def test_a_slice_checks_the_whole_listing(self):
        self.example("two").unlink()
        commit = self.compiler()
        status, out = self.compare(commit, commit, "--slice", "1/2")
        self.assertEqual(status, 2, out)
        self.assertIn("has no examples/two.gadt", out)

    def test_refused_slices(self):
        for options, message in ((("--slice", "1/2", "--only", "one"), "not allowed with argument"),
                                 (("--slice", "0/2"), "bad slice '0/2'"),
                                 (("--slice", "3/2"), "bad slice '3/2'")):
            with self.subTest(options=options), contextlib.redirect_stderr(io.StringIO()) as err:
                with self.assertRaises(SystemExit) as exit_:
                    ce.main(["base", "new", str(self.root / "out"), *options])
                self.assertEqual(exit_.exception.code, 2)
                self.assertIn(message, err.getvalue())

    def test_a_name_that_does_not_fit_the_reports_is_refused(self):
        # macOS cannot store the last of these names.
        names = ["a\tb", "a\nb", "a b", "é"] + ["\udcff"] * (sys.platform == "linux")
        for name in names:
            with self.subTest(name=ascii(name)):
                path = self.example(name, b"a program\n")
                commit = self.compiler()
                for options in ((), ("--ocamlc", "--only", "one")):
                    status, out = self.compare(commit, commit, *options)
                    self.assertEqual(status, 2, out)
                    self.assertIn("has an example with an unsupported name: '", out)
                    self.assertFalse(list(self.root.glob(f"out{self.runs}/*.programs")))
                path.unlink()

    def test_the_attempts_of_ocamlc_are_reported(self):
        base = self.compiler({"two": (1, "let x = 2"), "three": (None, "")})
        new = self.compiler({"one": (1, "let x = 1"), "two": (2, "let x = 2"), "three": (None, "")})
        status, out = self.compare(base, new, "--ocamlc")
        # The texts agree, so the attempts alone do not fail the comparison.
        self.assertEqual(status, 0, out)
        self.assertIn("4 with the same export, 0 lost, 0 with another export, 0 undecided, "
                      "and 2 that the base refuses", out)
        self.assertIn("""
base: attempt 1 of ocamlc accepts 2 exports
base: attempt 2 of ocamlc accepts 2 exports: two/as_written, two/full_annot
base: no attempt of ocamlc accepts 2 exports: three/as_written, three/full_annot
new: attempt 2 of ocamlc accepts 2 exports: one/as_written, one/full_annot
new: attempt 3 of ocamlc accepts 2 exports: two/as_written, two/full_annot
new: no attempt of ocamlc accepts 2 exports: three/as_written, three/full_annot
4 exports are accepted at another attempt: one/as_written (1 to 2), one/full_annot (1 to 2), \
two/as_written (2 to 3), two/full_annot (2 to 3)
""", out)
        # The attempts come with the results that are reused.
        _, again = self.compare(base, new, "--ocamlc", "--reuse", self.root / f"out{self.runs}")
        self.assertIn("base: 6 of 6 results are reused", again)
        summary = slice(out.index("\nbase: attempt"), out.index(" exports are accepted at another"))
        self.assertIn(out[summary], again)

    def attempts(self):
        text = (self.root / f"out{self.runs}" / "attempts.tsv").read_text(encoding="utf-8")
        return [line.split("\t") for line in text.splitlines()]

    def test_every_export_has_its_attempts_in_the_file(self):
        many = [f"many{number:02}" for number in range(21)]
        for name in ("first", *many):
            self.example(name)
        base = self.compiler({"one": "refuse", "two": "die", **{name: (1, "let x = 1") for name in many}})
        status, out = self.compare(base, self.compiler({"three": ("silent", "let x = 1")}), "--ocamlc")
        self.assertEqual(status, 3, out)
        rows = {"first": ("1", "1"), "one": ("refused: No answer in type: a", "1"),
                "two": ("undecided: killed by signal 9", "1"),
                "three": ("1", "not reported"), **{name: ("2", "1") for name in many}}
        self.assertEqual(self.attempts(), [["export", "base", "new"]] + [
            [f"{name}/{level}", *rows[name]] for name in sorted(rows) for level in ce.LEVELS])
        # The summary leaves names out, and points to the file.
        self.assertIn("base: attempt 2 of ocamlc accepts 42 exports: many00/as_written, ", out)
        self.assertIn(" and 22 more\n", out)
        self.assertIn(f"out{self.runs}/attempts.tsv has the attempt of every export\n", out)

    def test_attempts_are_reported_when_the_base_refuses_everything(self):
        base, new = self.compiler({"one": (None, "")}), self.compiler({"one": (1, "let x = 1")})
        status, out = self.compare(base, new, "--ocamlc", "--only", "one")
        self.assertEqual(status, 2, out)
        self.assertIn("the base refuses all 2 programs", out)
        self.assertIn("base: no attempt of ocamlc accepts 2 exports: one/as_written, one/full_annot\n", out)
        self.assertEqual(self.attempts()[1:], [[f"one/{level}", "refused: ocamlc rejects the export", "2"]
                                               for level in ce.LEVELS])

    def test_an_export_that_ocamlc_stops_accepting_is_lost(self):
        base, new = self.compiler(), self.compiler({"one": (None, "")})
        status, out = self.compare(base, new, "--ocamlc")
        self.assertEqual(status, 1, out)
        self.assertIn("-- LOST one/as_written: -no_check\n   new: refused: ocamlc rejects the export\n", out)
        # Without the option, nothing compiles the exports.
        status, out = self.compare(base, new)
        self.assertNotIn("ocamlc", out)

    def test_exports_that_the_compiler_does_not_verify_are_named(self):
        base, new = self.compiler(), self.compiler({"one": ("silent", "let x = 1")})
        status, out = self.compare(base, new, "--ocamlc", "--only", "one")
        self.assertEqual(status, 0, out)
        self.assertIn("\nbase: attempt 1 of ocamlc accepts 2 exports\n"
                      "new: 2 exports without a report of ocamlc: one/as_written, one/full_annot\n", out)

    def test_the_programs_are_those_of_the_new_commit(self):
        base = self.compiler()
        self.example("three").unlink()
        self.example("four")
        status, out = self.compare(base, self.compiler())
        self.assertEqual(status, 0, out)
        self.assertIn("Not compared, because the new commit lacks them: three\n", out)
        self.assertIn("6 programs: 6 with the same export", out)
        # A listed program must exist, or its options would never be used. A
        # renamed one would lose them, also when it alone is compared.
        self.example("two").unlink()
        self.example("renamed")
        new = self.compiler()
        for options in ((), ("--only", "renamed")):
            with self.subTest(options=options):
                status, out = self.compare(base, new, *options)
                self.assertEqual(status, 2, out)
                self.assertIn("has no examples/two.gadt", out)


if __name__ == "__main__":
    unittest.main()
