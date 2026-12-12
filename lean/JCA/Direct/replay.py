"""Compile both independent-witness instances and replay the positive Z3 model."""

import json
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]


def run(command, data):
    result = subprocess.run(
        command, input=data, cwd=ROOT, text=True, stdout=subprocess.PIPE, check=False
    )
    if result.returncode:
        raise RuntimeError(result.stdout[:1500])
    return result.stdout


def lean(expression):
    return run(
        ["lake", "env", "lean", "--stdin"],
        f"import JCA.Direct.Example\nopen JCA.Direct.Example\n#eval {expression}\n",
    )


def solve(positive):
    formula = lean("emit " + str(positive).lower())
    header = formula.split("\n", 1)[0].split()
    if header[:2] != ["p", "cnf"]:
        raise RuntimeError(formula[:500])
    size, clauses = map(int, header[2:])
    output = run(["z3", "-dimacs", "-in"], formula).splitlines()
    status = "s SATISFIABLE" if positive else "s UNSATISFIABLE"
    if not output or output[0] != status:
        raise RuntimeError(str(output)[:500])
    print(f"{clauses} clauses, {output[0][2:]}", flush=True)
    if positive:
        bits = bytearray(b"0" * size)
        for line in output[1:]:
            if line.startswith("v "):
                for literal in map(int, line.split()[1:]):
                    if literal > 0:
                        bits[literal - 1] = ord("1")
        with tempfile.TemporaryDirectory() as directory:
            file = Path(directory) / "tape"
            file.write_bytes(bits)
            print(lean(f"test {json.dumps(str(file))}"), end="")


if __name__ == "__main__":
    subprocess.run(["lake", "-q", "build", "JCA.Direct.Example"], cwd=ROOT, check=True)
    solve(True)
    solve(False)
