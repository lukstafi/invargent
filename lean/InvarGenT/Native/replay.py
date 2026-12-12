"""Exercise the default checker and both OCaml compilers on a 63-bit host."""
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
VALUE = -4611686018427387903
CUT = -(2**61)
CONTRACT = "val pack : ∀n[0 ≤ n + 2305843009213693952 ∧ n ≤ 0]. Integer n → Seed"


def invoke(*cmd, cwd):
    return run(cmd, cwd=cwd, capture_output=True, text=True, timeout=90)


def execute(ocaml, directory, outcome):
    run([ocaml, "-o", "answer", "example.ml"], cwd=directory, check=True)
    result = invoke(directory / "answer", cwd=directory)
    if outcome == "assertion":
        if not (result.returncode and "Assert_failure" in result.stderr):
            raise RuntimeError(f"expected assertion from {ocaml}, got {result}")
    elif result.returncode:
        raise RuntimeError(result.stderr)


def test(compiler, directory, variant, number, outcome):
    source = HERE.joinpath(variant + ".gadt").read_text()
    original = CUT if variant == "guarded" else VALUE
    case = directory / "example.gadt"
    call = f"pack ({original})"
    if source.count(call) != 1:
        raise ValueError(f"expected one call to {call}")
    case.write_text(source.replace(call, f"pack ({number})"))
    log = directory / "queries.smt2"
    compile_result = invoke(compiler, "-check_log", log, case, cwd=directory)
    diagnostic = compile_result.stdout + compile_result.stderr
    if outcome == "rejected":
        if not (compile_result.returncode and "Callee guard" in diagnostic):
            raise RuntimeError(diagnostic)
    else:
        if compile_result.returncode or "unsat" not in log.read_text():
            raise RuntimeError(diagnostic)
        if variant == "guarded":
            signature = " ".join(case.with_suffix(".gadti").read_text().split())
            if CONTRACT not in signature:
                raise RuntimeError(f"unexpected signature {signature}")
        for ocaml in ["ocamlc", "ocamlopt"]:
            execute(ocaml, directory, outcome)
    print(f"{variant:8s} {number:20d}  {outcome}")


def main():
    with TemporaryDirectory() as temporary:
        d = Path(temporary)
        probe = d / "probe.ml"
        probe.write_text("let () = print_int Sys.int_size\n")
        if invoke("ocaml", probe, cwd=d).stdout != "63":
            raise SystemExit("This example needs a 63-bit OCaml int")
        run(["dune", "build", "--build-dir", d / "out", "src/Main.exe"],
            cwd=ROOT, check=True)
        compiler = d / "out/default/src/Main.exe"
        for i, (number, raw, guarded) in enumerate([
            (VALUE, "assertion", "rejected"),
            (CUT - 1, "assertion", "rejected"),
            (CUT, "returns", "returns"),
            (-1, "returns", "returns"),
            (0, "returns", "returns"),
            (1, "rejected", "rejected"),
        ]):
            for variant, outcome in [("guard", raw), ("guarded", guarded)]:
                case = d / f"{variant}{i}"
                case.mkdir()
                test(compiler, case, variant, number, outcome)


if __name__ == "__main__":
    main()
