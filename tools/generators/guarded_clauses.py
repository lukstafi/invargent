"""Matches whose clauses have one to three comparisons each, in front of calls with a
precondition, results with a bound and assertions (#992)."""

PRELUDE = """\
external let pos : ∀n[1 ≤ n]. Integer n → Bool = "fun _ -> true"
external let below : ∀i, j[i ≤ j]. Integer i → Integer j → Bool = "fun _ _ -> true"
external let abs : ∀n. Integer n → ∃k[0 ≤ k]. Integer k = "fun n -> n"
datatype Box : int
datacons Full : ∀n[0 ≤ n]. Integer n ⟶ Box n
datacons Debt : ∀n[n ≤ 0]. Integer n ⟶ Box n
"""


def program(rnd):
    boxed = rnd.random() < 0.4

    def operand(names):
        if rnd.random() < 0.45:
            return str(rnd.randrange(5))
        name = rnd.choice(names)
        return rnd.choice([name] * 4 + [f"{name} + 1", f"2 * {name}"])

    def guard(names):
        sides = [rnd.choice(names), operand(names)]
        rnd.shuffle(sides)
        return " <= ".join(sides)

    def body(names, guarded):
        kind = rnd.random()
        if guarded and kind < 0.15:
            return "assert false"
        if kind < 0.45:
            return f"pos {rnd.choice(names)}"
        if kind < 0.75:
            return f"below {operand(names).join('()')} {rnd.choice(names)}"
        if kind < 0.85:
            return f"(let k = abs {rnd.choice(names)} in below 0 k)"
        return rnd.choice(["True", "False"])

    def clause(pattern, names, guarded):
        guards = " && ".join(guard(names) for _ in range(rnd.choice([1, 1, 2, 2, 3])))
        return f"{pattern}{' when ' + guards if guarded else ''} -> {body(names, guarded)}"

    clauses = []
    for _ in range(rnd.randint(1, 3)):
        pattern = rnd.choice(["Full y", "Debt y"]) if boxed else "y"
        clauses.append(clause(pattern, ["y", "v"], True))
    if boxed and rnd.random() < 0.5:
        clauses += [clause(f"{name} y", ["y", "v"], False) for name in ("Full", "Debt")]
    else:
        clauses.append("_ -> " + rnd.choice(["True", "False", "pos v"]))
    scheme = ""
    if rnd.random() < 0.3:
        known = rnd.choice(["", "[1 ≤ m]", "[n ≤ m]", "[1 ≤ n ∧ n ≤ m]"])
        scheme = f" : ∀n, m{known}. {'Box' if boxed else 'Integer'} n → Integer m → Bool"
    return PRELUDE + f"let f{scheme} = fun u v -> match u with {' | '.join(clauses)}\n"
