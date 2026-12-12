"""Compare the Lean controls with InvarGenT and both OCaml compilers."""
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
OCAML = ("ocamlc", "ocamlopt")


def call(directory, *cmd, reject=None):
    p = run(cmd, cwd=directory, text=True, capture_output=True, timeout=90)
    output = p.stdout + p.stderr
    if reject is None:
        if p.returncode:
            raise RuntimeError(f"{cmd} failed\n{output}")
    elif p.returncode == 0 or reject not in output:
        raise RuntimeError(f"{cmd} should report {reject}\n{output}")
    return output


def prepare(work, name, source, *options, reject=None):
    directory = work / name
    directory.mkdir()
    (directory / "case.gadt").write_text(source)
    compiler = work / "build/default/src/Main.exe"
    output = call(directory, compiler, "-check_log", "queries.smt2", *options,
                  "case.gadt", reject=reject)
    if reject is not None:
        print(name, "rejected with", reject)
    return directory, output


def execute(directory, check, failure=False):
    (directory / "test.ml").write_text(f"let () = assert ({check})\n")
    for compiler in OCAML:
        call(directory, compiler, "-o", "answer", "case.ml", "test.ml")
        call(directory, directory / "answer", reject="Match_failure" if failure else None)
    print(directory.name, "Match_failure" if failure else check)


def aliases(work):
    alias = (HERE / "alias.gadt").read_text()
    prepare(work, "bare", alias.replace("let y = x in y", "x"), reject="is not a value")
    illegal = "not allowed as right-hand side of let rec"
    prepare(work, "export", alias, reject=illegal)
    directory, _ = prepare(work, "hidden", alias, "-no_verif")
    signature = " ".join((directory / "case.gadti").read_text().split())
    if signature != "val x : ∀n. Integer n val check : Integer 0":
        raise RuntimeError(f"unexpected interface {signature}")
    for compiler in OCAML:
        call(directory, compiler, "-c", "case.ml", reject=illegal)
    print(directory.name, signature, "then rejected by OCaml")
    shadow = "let rec x : Integer 0 = let x = 0 in x\n"
    execute(prepare(work, "shadow", shadow)[0], "Case.x = 0")
    tower = (HERE / "tower.gadt").read_text()
    execute(prepare(work, "tower", tower)[0], "Case.root == Case.view")


def guards(work):
    original = (ROOT / "examples/only_guarded_arm.gadt").read_text()
    prepare(work, "dead", original, reject="Unreachable match arm")
    dead, _ = prepare(work, "allowed", original, "-allow_dead_code")
    execute(dead, "Case.at_zero", failure=True)

    bands = (HERE / "bands.gadt").read_text()
    for name, source, failure in [
        ("adjacent", bands, False),
        ("gap", bands.replace("n + 1", "n + 2"), True),
    ]:
        directory, output = prepare(work, name, source)
        if "partial-match" not in output:
            raise RuntimeError(f"missing warning for {name}\n{output}")
        execute(directory, "not Case.answer", failure)
    overlap = bands.replace("n + 1", "n + 0").replace("Pick (-3)", "Pick (-2)")
    execute(prepare(work, "overlap", overlap)[0], "Case.answer")


def main():
    with TemporaryDirectory() as temporary:
        work = Path(temporary).resolve()
        call(ROOT, "dune", "build", "--build-dir", work / "build", "src/Main.exe")
        aliases(work)
        guards(work)


if __name__ == "__main__":
    main()
