"""Replay arithmetic abduction through InvarGenT and run each accepted OCaml file."""
import replay_support
replay_support.guard(__name__, __file__, revision="f159a3e", compiler="--compiler")
import argparse
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
SOURCE = (HERE / "joint_affine_abduction.gadt").read_text()
AXIS, rest = SOURCE.split("datatype Bounds")
BOX = "datatype Bounds" + rest.split("external let verify")[0]
VERIFY = "external let verify" + rest.split("external let verify")[1].split("let axes")[0]


def run(compiler, source, *, accept=True, options=()):
    with TemporaryDirectory() as temp:
        path = Path(temp) / "example.gadt"
        path.write_text(source)
        c = subprocess.run([compiler, *options, "-full_annot", path],
                           capture_output=True, text=True)
        if not accept:
            assert c.returncode != 0 and any(message in c.stdout + c.stderr for message in
                   ("Contradiction in ", "No answer", "abduction failed")), c
            return
        assert c.returncode == 0 and "exited with code 0" in c.stdout, c
        if c.returncode == 0:
            subprocess.run(["ocaml", "-noinit", path.with_suffix(".ml")],
                           capture_output=True, check=True)
            return path.with_suffix(".gadti").read_text()


def grid(slopes, *, sorted_indices=True):
    sort = "int" if sorted_indices else "num"
    names = ["Origin", "East", "North", "Top", "Back"][:1+len(slopes)]
    lines = ["datatype Grid : " + " * ".join(sort for _ in slopes)]
    for i, name in enumerate(names):
        indices = ",".join(str(int(i == j+1)) for j in range(len(slopes)))
        lines.append(f"datacons {name} : Grid ({indices})")
    values = list(zip(names, [0, *slopes]))
    lines.append("let f = function " + " | ".join(f"{k} -> {v}" for k, v in values))
    lines.append(replay_support.int_source(VERIFY, sorted_indices))
    calls = ", ".join(f"verify (f {k}) {v}" for k, v in values)
    lines.append(f"let samples = ({calls})")
    return "\n".join(lines)


def box(arity, *, sorted_indices=True):
    sort = "int" if sorted_indices else "num"
    num_ty = "Integer" if sorted_indices else "Num"
    public = [f"i{k}" for k in range(arity)]
    hidden = [f"j{k}" for k in range(arity)]
    args = [f"x{k}" for k in range(arity)]
    bounded = "Bounds (" + ",".join(public) + ")"
    premise = " ∧ ".join(f"{h}≤{i}" for h, i in zip(hidden, public))
    within = "external let within" + replay_support.int_source(BOX, sorted_indices).split("external let within")[1].split("let check")[0]
    return "\n".join([
        "datatype Bounds : " + " * ".join([sort] * arity),
        f"datacons Bounded : ∀{','.join(public + hidden)}[{premise}]. " +
        " * ".join(f"{num_ty} {h}" for h in hidden) + f" ⟶ {bounded}",
        within,
        f"let check = function Bounded ({','.join(args)}) -> fun cap -> within ({'+'.join(args)}) cap",
        f"let exported : ∀{','.join(public + ['n'])}[{'+'.join(public)}≤n]. {bounded} → {num_ty} n → Bool = check",
    ])


def check(compiler, before):
    sorted_indices = replay_support.sorted_indices(compiler)
    num_ty = "Integer" if sorted_indices else "Num"
    source_all = replay_support.int_source(SOURCE, sorted_indices)
    box_src = replay_support.int_source(BOX, sorted_indices)
    run(compiler, source_all)
    run(compiler, source_all + "\nlet bad = verify (value East) 8\n", accept=False)
    run(compiler, source_all + "\nlet bad = check (Bounded (3,4)) 6\n", accept=False)
    run(compiler, source_all + "\nlet bad = check_two (Two (4,4)) 5\n", accept=False)
    run(compiler, box_src.replace("k≤i ∧ l≤j", "k≤i"), accept=False)
    if before:
        before_sorted = replay_support.sorted_indices(before)
        before_ty = "Integer" if before_sorted else "Num"
        for source, name, annotation in [
            (replay_support.int_source(AXIS, before_sorted), "value", f"∀i,j. Axis (i,j) → {before_ty} (7 i + 11 j)"),
            (replay_support.int_source(BOX, before_sorted), "check", f"∀i,j,k[i+j≤k]. Bounds (i,j) → {before_ty} k → Bool"),
        ]:
            run(before, source, accept=False)
            run(before, source.replace(f"let {name} =", f"let {name} : {annotation} ="))
    for slopes in [[37, -23], [7, 11, 13], [7, 11, 13, 17]]:
        run(compiler, grid(slopes, sorted_indices=sorted_indices), options=("-num_abduction_rotations", "1"))
    for arity in [3, 4, 6]:
        run(compiler, box(arity, sorted_indices=sorted_indices))
    for premise, expression, guard in [
        ("k+l≤i ∧ k + -1 l≤j", "3*x+y", "2 i+j≤n"),
        ("k≤i ∧ j≤l", "7*x + -11*y", "7 i≤11 j+n"),
    ]:
        source = box_src.replace("k≤i ∧ l≤j", premise).replace("(x+y)", f"({expression})")
        run(compiler, source + f"let exported : ∀i,j,n[{guard}]. Bounds (i,j) → {num_ty} n → Bool = check\n")
    # Before successful declarations were reconsidered, this scheme used just one bound.
    single = box_src.replace(f"k,l[k≤i ∧ l≤j]. {num_ty} k * {num_ty} l", f"k[k≤i ∧ k≤j]. {num_ty} k")
    single = single.replace("Bounded (x,y)", "Bounded x").replace("(x+y)", "x")
    clients = ('external let left : Bounds (0,6) = "Bounded 0"\n'
               'external let right : Bounds (8,2) = "Bounded 2"\n'
               'let uses = (check left 0, check right 2)\n')
    exact = f"let check : ∀i,j,n[min(i,j)≤n]. Bounds (i,j) → {num_ty} n → Bool ="
    run(compiler, single.replace("let check =", exact) + clients)
    if (sig := run(compiler, single)) is not None:
        inferred = " ".join(sig.split("val check :")[1].split())
        run(compiler, single + clients, accept="min (" in inferred)
        print("Single-payload example, inferred scheme:", inferred)
    else:
        replay_support.skip(("single-payload clients",), "require the inferred check signature")
    print("Arithmetic abduction examples and rejection controls passed.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compiler", type=Path, required=True)
    parser.add_argument("--before", type=Path)
    args = parser.parse_args()
    check(args.compiler.resolve(), args.before.resolve() if args.before else None)
