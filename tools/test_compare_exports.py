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
# else for its source. A dictionary has the texts of an export by name, where None
# stands for a text that the compiler refuses to write.
MAIN = f"""#!{sys.executable}
import json, os, signal, sys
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
if not {{"-no_verif", "-no_ml"}} & set(options) and rejected != "silent":
    command = 'InvarGenT: Command "ocamlc -w -25 -c p.ml" exited with code '
    print((command + "2\\n") * (rejected or 0) + command + ("0" if rejected is not None else "2"))
    if rejected is None:
        sys.exit(2)
if "-ml_texts" in options:
    texts = export if isinstance(export, (dict, list)) else {{"plain": export, "binding": export}}
    entries = texts if isinstance(texts, list) else [
        {{"name": name, **({{"refused": "a pattern"}} if text is None else {{"text": text}})}}
        for name, text in texts.items()]
    with open("p.texts", "w", encoding="utf-8", errors="surrogateescape", newline="") as out:
        json.dump(entries, out, ensure_ascii=False)
if isinstance(export, (dict, list)):
    if "-no_ml" not in options and isinstance(export, dict) and not any(export.values()):
        sys.exit("No export")
    export = "let x = 1"
with open("p.ml", "w", encoding="utf-8", errors="surrogateescape", newline="") as out:
    out.write(f"(* {{source}} {{' '.join(options)}} *)\\n{{export}}\\n")
"""

LISTING = """program\tin_suite\tin_manifest\tflags\texpected_rejection\tmust_decide
one\tactive\t1\t\t\t0
two\tactive\t1\t-allow_dead_code -full_annot\t#1\t0
"""
OPTIONS = ("-no_check", "-no_verif", "-full_annot", "-allow_dead_code")

# It rejects a text with the word `wrong`, and stops for another reason at `broken`.
OCAMLC = """#!/bin/sh
[ "$1" = -version ] && { echo 5.0; exit; }
[ "$*" = "-w -a -color never -c p.ml" ] || exit 9
grep -q broken p.ml && exit 3
grep -q slow p.ml && exec sleep 60
grep -q wrong p.ml && { echo "Error: $(cat p.ml)"; exit 2; }
exit 0
"""

GENERATOR = """
def program(rnd):
    return f"generated {rnd.randrange(3)}"
"""


class CompareExportsBase(generated.Repository):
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


class CompareExportsTest(CompareExportsBase):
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


class TextsTest(CompareExportsBase):
    """The comparison of every text, with `--texts`."""

    def setUp(self):
        super().setUp()
        self.script("bin/ocamlc", OCAMLC)
        self.generator = self.script("generator.py", GENERATOR)

    def compiler(self, verdicts=None, known=(*OPTIONS, "-no_ml", "-ml_texts", "p.texts")):
        return super().compiler(verdicts, known)

    def texts(self, base, new, *options, only="one"):
        return self.compare(base, new, "--texts", "7/1", "--generator", self.generator,
                            *(("--only", only) if only else ()), *options)

    def table(self):
        text = (self.root / f"out{self.runs}" / "texts.tsv").read_text(encoding="utf-8")
        return [line.split("\t") for line in text.splitlines()]

    def test_a_change_of_a_later_text_fails(self):
        base = self.compiler({"one": {"plain": "let x = 1", "binding": "let x = 2", "naming": "let x = 2"}})
        new = self.compiler({"one": {"plain": "let x = 1", "binding": "let x = 3", "naming": "let x = 3"}})
        status, out = self.texts(base, new)
        self.assertEqual(status, 1, out)
        self.assertEqual(out.count("\n-- "), 2, out)
        self.assertIn("-- CHANGED one/as_written/binding+naming: -no_check -no_ml -ml_texts p.texts\n"
                      "   --- base\n   +++ new\n   -let x = 2\n   +let x = 3\n", out)
        self.assertIn("6 texts: 4 with the same text, 0 lost, 2 with another text, 0 undecided, and 0 "
                      "that the base refuses.", out)
        # The tool sees only the first text without the option.
        status, out = self.compare(base, new, "--only", "one")
        self.assertEqual(status, 0, out)

    def test_texts_that_change_apart_are_reported_apart(self):
        base = self.compiler({"one": {"plain": "let x = 1", "binding": "let x = 1"}})
        status, out = self.texts(base, self.compiler({"one": {"plain": "let x = 1", "binding": "let x = 2"}}))
        self.assertEqual(status, 1, out)
        self.assertIn("-- CHANGED one/as_written/binding: ", out)
        self.assertNotIn("CHANGED one/as_written/plain", out)

    def test_a_later_text_that_ocamlc_stops_accepting_is_rejected(self):
        status, out = self.texts(
            self.compiler({"one": {"plain": "let x = 1", "binding": "let x = 2"}}),
            self.compiler({"one": {"plain": "let x = 1", "binding": "wrong", "naming": "wrong"}}))
        self.assertEqual(status, 1, out)
        place = self.root / "out1" / "texts"
        self.assertRegex(out, r"-- REJECTED one/as_written/binding\+naming: -no_check -no_ml -ml_texts p\.texts\n"
                         rf"   ocamlc accepts the earlier text plain and rejects this one, {place}/\d+/p\.ml:\n"
                         r"   Error: wrong\n")
        self.assertIn("2 exports with a later text that ocamlc rejects after an earlier one that it accepts, "
                      "in the new commit alone: one/as_written/binding+naming, one/full_annot/binding+naming\n", out)

    def test_a_rejected_text_that_the_base_has_under_no_name_fails(self):
        # No text that both commits have differs.
        base = self.compiler({"one": {"plain": "let x = 1"}})
        status, out = self.texts(base, self.compiler({"one": {"plain": "let x = 1", "naming": "wrong"}}),
                                 "--generator", self.script("constant.py", "def program(rnd): return 'one'\n"))
        self.assertEqual(status, 1, out)
        self.assertIn(" 0 lost, 0 with another text", out)
        self.assertIn("-- REJECTED one/as_written/naming: ", out)
        self.assertIn("Not compared, because the base has no text of that name: naming\n", out)

    def test_a_rejected_text_of_both_commits_is_only_named(self):
        texts = {"plain": "let x = 1", "binding": "wrong"}
        base = self.compiler({"one": texts})
        status, out = self.texts(base, self.compiler({"one": texts, "nothing": "changes"}))
        self.assertEqual(status, 0, out)
        self.assertNotIn("-- REJECTED", out)
        self.assertIn("2 exports with a later text that ocamlc rejects after an earlier one that it accepts, "
                      "on both sides: one/as_written/binding, one/full_annot/binding\n", out)
        # It hides no other rejected text of the same export.
        status, out = self.texts(base, self.compiler({"one": {**texts, "naming": "wrong too"}}))
        self.assertEqual(status, 1, out)
        self.assertIn("-- REJECTED one/as_written/naming: ", out)
        self.assertNotIn("REJECTED one/as_written/binding", out)
        self.assertIn(" in the new commit alone: one/as_written/naming, one/full_annot/naming\n", out)

    def test_a_rejected_text_that_the_new_commit_repairs_is_named(self):
        status, out = self.texts(self.compiler({"one": {"plain": "let x = 1", "binding": "wrong"}}),
                                 self.compiler({"one": {"plain": "let x = 1", "binding": "let x = 2"}}))
        self.assertEqual(status, 1, out)
        self.assertIn("-- CHANGED one/as_written/binding", out)
        self.assertIn(", in the base alone: one/as_written/binding, one/full_annot/binding\n", out)

    def test_a_text_rejected_before_the_first_accepted_one_is_no_defect(self):
        texts = {"plain": "wrong", "annotated": None, "binding": "let x = 1"}
        base = self.compiler({"one": {**texts, "plain": "let x = 1", "annotated": "let x = 1"}})
        status, out = self.texts(base, self.compiler({"one": texts}))
        self.assertEqual(status, 1, out)
        self.assertNotIn("-- REJECTED", out)
        self.assertIn("-- CHANGED one/as_written/plain: ", out)
        # The compiler does not try the first text again.
        commit = self.compiler({"one": {**texts, "plain-split": "wrong"}})
        status, out = self.texts(commit, commit)
        self.assertEqual(status, 0, out)
        self.assertNotIn("accepts, on both sides: ", out)

    def test_a_text_that_the_compiler_stops_writing_is_lost(self):
        whole, part = ({"one": {"plain": "let x = 1", "binding": text}} for text in ("let x = 2", None))
        base, new = self.compiler(whole), self.compiler(part)
        status, out = self.texts(base, new)
        self.assertEqual(status, 1, out)
        self.assertIn("-- LOST one/as_written/binding: -no_check -no_ml -ml_texts p.texts\n"
                      "   new: refused: a pattern\n", out)
        status, out = self.texts(new, base)
        self.assertEqual(status, 0, out)
        self.assertIn("and 2 that the base refuses. Of these, the new commit gives 2 one.", out)

    def test_a_name_that_the_new_commit_lacks_is_lost(self):
        status, out = self.texts(self.compiler({"one": {"plain": "let x = 1", "binding": "let x = 2"}}),
                                 self.compiler({"one": {"plain": "let x = 1"}}))
        self.assertEqual(status, 1, out)
        self.assertIn("LOST: the new commit has no text of the name binding\n", out)
        status, out = self.texts(self.compiler({source: {"plain": "x"} for source in ("one", "generated 0")}),
                                 self.compiler({source: {"first": "x"} for source in ("one", "generated 0")}),
                                 "--generator", self.script("constant.py", "def program(rnd): return 'one'\n"))
        self.assertEqual(status, 2, out)
        self.assertIn("no text has the same name on both sides", out)

    def test_a_program_without_texts_has_one_row(self):
        for verdict, status, line in (("refuse", 1, "-- LOST one/as_written: "),
                                      ("die", 3, "2 undecided in the new commit alone (killed by signal 9): "
                                                 "one/as_written, one/full_annot\n")):
            with self.subTest(verdict=verdict):
                found, out = self.texts(self.compiler(), self.compiler({"one": verdict}))
                self.assertEqual(found, status, out)
                self.assertIn(line, out)

    def test_a_rejected_text_beside_an_undecided_base_is_undecided(self):
        new = self.compiler({"one": {"plain": "let x = 1", "binding": "wrong"}})
        status, out = self.texts(self.compiler({"one": "die"}), new)
        self.assertEqual(status, 3, out)
        self.assertIn("in the new commit, with an undecided base: one/as_written/binding, one/full_annot/binding\n", out)
        # A base without the export leaves no doubt.
        status, out = self.texts(self.compiler({"one": "refuse"}), new)
        self.assertEqual(status, 1, out)
        self.assertIn("-- REJECTED one/as_written/binding: ", out)

    def test_a_fault_is_new_only_beside_a_definite_answer(self):
        # Each pair of exports, the status, and where the fault of `binding` is listed.
        for base, new, status, where in (
                # The base's own text is undecided. The change of the text is a failure by itself.
                ({"plain": "ok", "binding": "broken"}, {"plain": "ok", "binding": "wrong"}, 1,
                 "in the new commit, with an undecided base"),
                # Equal texts, and the base's earlier one may be accepted.
                ({"plain": "broken", "binding": "wrong"},
                 {"plain": "broken", "annotated": "ok", "binding": "wrong"}, 3,
                 "in the new commit, with an undecided base"),
                # The base accepts another earlier text, so its fault is certain.
                ({"plain": "broken", "annotated": "ok", "binding": "wrong"},
                 {"plain": "broken", "annotated": "ok", "binding": "wrong"}, 3, "on both sides"),
                # An undecided text after the rejected one says nothing about it.
                ({"plain": "wrong too", "binding": "wrong", "naming": "broken"},
                 {"plain": "ok", "binding": "wrong", "naming": "broken"}, 1, "in the new commit alone"),
                ({"plain": "ok", "binding": "wrong"}, {"plain": "ok", "binding": "broken"}, 1,
                 "in the base, with an undecided new commit"),
                ({"plain": "ok", "binding": "wrong"}, "die", 3, "in the base, with an undecided new commit")):
            with self.subTest(base=base, new=new):
                found, out = self.texts(self.compiler({"one": base}), self.compiler({"one": new}))
                self.assertEqual(found, status, out)
                listed = [line for line in out.splitlines() if "exports with a later text" in line and ": " in line]
                self.assertEqual(listed, [
                    "2 exports with a later text that ocamlc rejects after an earlier one that it accepts, "
                    f"{where}: one/as_written/binding, one/full_annot/binding"])
                self.assertEqual("-- REJECTED" in out, where == "in the new commit alone", out)

    def test_every_rejected_text_is_named(self):
        sources = [f"generated {number}" for number in range(21)]
        texts = {"plain": "ok", "binding": "wrong"}
        generator = self.script("many.py", "def program(rnd): return f'generated {rnd.randrange(21)}'\n")
        both = self.compiler({source: texts for source in sources})
        killed = self.compiler({source: "die" for source in sources})
        for base, status, where in ((both, 0, "on both sides"), (killed, 3, "with an undecided base")):
            found, out = self.texts(base, both, "--generator", generator, "--texts", "7/21")
            self.assertEqual(found, status, out)
            [line] = [line for line in out.splitlines() if f"{where}: " in line]
            self.assertTrue(line.startswith("42 exports "), line)
            self.assertEqual(line.count("/binding"), 42)

    def test_a_program_whose_texts_are_all_refused_keeps_the_reasons(self):
        refused = {"one": {"plain": None, "binding": None}}
        base, new = self.compiler({"one": {"plain": "ok", "binding": None}}), self.compiler(refused)
        status, out = self.texts(base, new)
        self.assertEqual(status, 1, out)
        self.assertIn("-- LOST one/as_written/plain: ", out)
        self.assertEqual(self.table()[1:3], [["one/as_written", "plain", "accepted, 1", "refused: a pattern"],
                                             ["one/as_written", "binding", "refused: a pattern", "refused: a pattern"]])

    def test_a_program_whose_texts_are_all_refused_has_no_export(self):
        refused, stopped = {"one": {"plain": None, "binding": None}}, {"one": "refuse"}
        for base, new in ((refused, stopped), (stopped, refused)):
            with self.subTest(base=base):
                status, out = self.texts(self.compiler(base), self.compiler(new))
                self.assertEqual(status, 0, out)
                self.assertIn("4 texts: 2 with the same text, 0 lost, 0 with another text, 0 undecided, "
                              "and 2 that the base refuses. Of these, the new commit gives 0 one.", out)
                self.assertIn("refused: a pattern", [field for row in self.table() for field in row])

    def test_a_text_that_ocamlc_does_not_decide_is_undecided(self):
        commit = self.compiler({"one": {"plain": "let x = 1", "binding": "broken", "naming": "slow"}})
        status, out = self.texts(commit, commit, "--timeout", "2")
        self.assertEqual(status, 3, out)
        for reason in "ocamlc ends with status 3", "no answer in 2 s":
            self.assertRegex(out, rf"\nundecided text .*/texts/\d+/p\.ml: {reason}\n")

    def test_every_text_is_in_the_table(self):
        commit = self.compiler({"one": {"plain": None, "binding": "let x = 2", "naming": "wrong"}})
        base = self.compiler({"one": {"plain": "let x = 3", "binding": "let x = 2"}})
        _, out = self.texts(base, commit)
        self.assertIn("texts.tsv has every text of every export\n", out)
        rows = self.table()
        self.assertEqual(rows[0], ["export", "text", "base", "new"])
        self.assertEqual(rows[1:4], [["one/as_written", "plain", "accepted, 1", "refused: a pattern"],
                                     ["one/as_written", "binding", "accepted, 2", "accepted, 2"],
                                     ["one/as_written", "naming", "none", "rejected, 4"]])
        self.assertEqual((self.root / "out1/texts/4/p.ml").read_text(encoding="utf-8"), "wrong")
        self.assertIn("new: exports where a text differs from all the earlier ones (and ocamlc accepts it): "
                      "plain 2 (2), binding 2 (2), naming 2 (0)\n", out)

    def test_texts_keep_their_bytes(self):
        exports = [{"one": {"plain": "let x = 1", "binding": f'"\udcff{end}"'}} for end in "\r\n"]
        status, out = self.texts(*map(self.compiler, exports))
        self.assertEqual(status, 1, out)
        self.assertIn('   -"\\xff\\r"\n   +"\\xff\n   +"\n', out)
        self.assertIn(b'"\xff\r"', [path.read_bytes() for path in self.root.glob("out1/texts/*/p.ml")])

    def test_generated_programs_join_the_examples(self):
        commit = self.compiler()
        status, out = self.texts(commit, commit, "--texts", "7/3", only=None)
        self.assertEqual(status, 0, out)
        runs = {path.parent.relative_to(next(self.root.glob("out1/new-*.programs"))).as_posix():
                path.read_text(encoding="utf-8").splitlines()[0] for path in
                self.root.glob("out1/new-*.programs/**/p.ml")}
        self.assertEqual(len(runs), 12)
        self.assertRegex(runs["7-3/1/full_annot"], r"^\(\* generated \d -no_check -no_ml -ml_texts p\.texts "
                                                   r"-allow_dead_code -full_annot \*\)$")
        # The slices divide the examples and the generated programs.
        parts = []
        for part in ("1/2", "2/2"):
            self.texts(commit, commit, "--texts", "7/3", "--slice", part, only=None)
            parts.append({path.parent.relative_to(next(self.root.glob(f"out{self.runs}/new-*.programs"))).as_posix()
                          for path in self.root.glob(f"out{self.runs}/new-*.programs/**/p.ml")})
        self.assertFalse(parts[0] & parts[1])
        self.assertEqual(parts[0] | parts[1], set(runs))
        # A slice can have generated programs alone. The repository has three examples.
        one = "def program(rnd): return f'generated {rnd.randrange(9)}'\n"
        status, out = self.texts(commit, commit, "--generator", self.script("more.py", one),
                                 "--texts", "7/5", "--slice", "4/5", only=None)
        self.assertEqual(status, 0, out)
        self.assertIn("\n2 texts: 2 with the same text", out)

    def test_the_default_programs_are_the_tuples(self):
        commit = self.compiler()
        status, out = self.compare(commit, commit, "--only", "one", "--texts", "1/2")
        self.assertEqual(status, 0, out)
        [program] = self.root.glob("out1/new-*.programs/1-2/1/as_written/p.gadt")
        self.assertIn("external let dup", program.read_text(encoding="utf-8"))

    def test_results_are_reused_and_their_texts_compiled_again(self):
        texts = {"plain": "let x = 1", "binding": "wrong"}
        base, new = self.compiler(), self.compiler({"one": texts})
        status, out = self.texts(base, new)
        self.assertEqual(status, 1, out)
        status, again = self.texts(base, new, "--reuse", self.root / "out1")
        self.assertEqual(status, 1, again)
        self.assertIn("new: 4 of 4 results are reused", again)
        self.assertIn("-- REJECTED one/as_written/binding: ", again)
        # The texts of an export are no answer to a comparison of exports.
        _, out = self.compare(base, new, "--only", "one", "--reuse", self.root / "out1")
        self.assertIn("new: 0 of 2 results are reused", out)

    def test_texts_that_cannot_be_read_are_an_error(self):
        entry = {"name": "plain", "text": "let x = 1"}
        for entries, message in (([entry, entry], "one/as_written has two texts with the name plain"),
                                 ([{"name": "plain"}], "refused")):
            with self.subTest(message=message):
                status, out = self.texts(self.compiler(), self.compiler({"one": entries}))
                self.assertEqual(status, 2, out)
                self.assertIn(message, out)

    def test_a_base_without_the_option_is_an_error(self):
        status, out = self.texts(super().compiler({}, OPTIONS), self.compiler())
        self.assertEqual(status, 2, out)
        self.assertIn("rejects the options of one/as_written", out)

    def test_options_that_exclude_each_other(self):
        for options, message in ((("--texts", "7/1", "--ocamlc"), "not allowed with argument"),
                                 (("--texts", "7"), "not SEED/COUNT"),
                                 (("--generator", "x.py"), "--generator needs --texts")):
            with self.subTest(options=options), contextlib.redirect_stderr(io.StringIO()) as err:
                with self.assertRaises(SystemExit) as exit_:
                    ce.main(["base", "new", str(self.root / "out"), *options])
                self.assertEqual(exit_.exception.code, 2)
                self.assertIn(message, err.getvalue())


if __name__ == "__main__":
    unittest.main()
