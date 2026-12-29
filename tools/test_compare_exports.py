#!/usr/bin/env python3
"""Unit tests for tools/compare_exports.py.

They need `git`. `dune`, z3, `ocamlc` and the compiler are scripts, as in
tools/test_compare_generated.py, so no test needs InvarGenT."""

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
