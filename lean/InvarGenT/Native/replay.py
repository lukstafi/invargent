"""Run the accepted native overflow example and its controls on a 63-bit OCaml."""
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
VALUE = -4611686018427387903
CUT = -(2**61)


def invoke(*cmd, cwd):
    return run(cmd, cwd=cwd, capture_output=True, text=True, timeout=90)


def test(compiler, directory, number, outcome):
    source = HERE.joinpath("guard.gadt").read_text()
    case = directory / "example.gadt"
    case.write_text(source.replace(str(VALUE), str(number)))
    log = directory / "queries.smt2"
    compile_result = invoke(compiler, "-check_log", log, case, cwd=directory)
    diagnostic = compile_result.stdout + compile_result.stderr
    if outcome == "rejected":
        if not (compile_result.returncode and "Callee guard" in diagnostic):
            raise RuntimeError(diagnostic)
    else:
        if compile_result.returncode or "unsat" not in log.read_text():
            raise RuntimeError(diagnostic)
        run(["ocamlc", "-o", "answer", "example.ml"], cwd=directory, check=True)
        result = invoke(directory / "answer", cwd=directory)
        if outcome == "assertion":
            if not (result.returncode and "Assert_failure" in result.stderr):
                raise RuntimeError(f"expected assertion at {number}, got {result}")
        elif result.returncode:
            raise RuntimeError(result.stderr)
    print(f"{number:20d}  {outcome}")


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
        for i, (number, expected) in enumerate([
            (VALUE, "assertion"), (CUT - 1, "assertion"),
            (CUT, "returns"), (-1, "returns"), (0, "returns"), (1, "rejected"),
        ]):
            case = d / str(i)
            case.mkdir()
            test(compiler, case, number, expected)


if __name__ == "__main__":
    main()
