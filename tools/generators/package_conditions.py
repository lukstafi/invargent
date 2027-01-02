"""An `if` or `eif` with one or two comparisons, where an operand opens a package of
its own: from `eif`, `ematch`, an `efunction`, a declared type or a written one. The
parser copies the condition of an `if` with one comparison (#1564)."""

PRELUDE = """\
external let isz : ∀n. Integer n → Bool = "fun n -> n = 0"
external let add : ∀m, n. Integer m → Integer n → Integer (m + n) = "(+)"
external let second : ∀m, n. Integer m → Integer n → Integer n = "fun _ n -> n"
external let size : ∀n. Integer n → ∃k[0 ≤ k]. Integer k = "abs"
external let pos : ∀n[1 ≤ n]. Integer n → Bool = "fun _ -> true"
external let below : ∀m, n[m ≤ n]. Integer m → Integer n → Bool = "fun _ _ -> true"
"""


def program(rnd):
    def number():
        return rnd.choice(["u", "v", "u", "v", "u + 1", "1", "2", "3"])

    def package(depth):
        test = f"isz {rnd.choice('uv')}"
        if depth and rnd.random() < 0.3:
            test = f"{rnd.choice('uv')} <= {operand(depth - 1)}"
            return f"let k = eif {test} then {number()} else {number()} in"
        return rnd.choice([
            f"let k = eif {test} then {number()} else {number()} in",
            f"let k = ematch {test} with True -> {number()} | False -> {number()} in",
            f"let g = efunction True -> {number()} | False -> {number()} in let k = g ({test}) in",
            f"let k = size {rnd.choice('uv')} in",
            "let rec g : ∀n. Integer n → ∃k[0 ≤ k]. Integer k = fun n -> size n in "
            f"let k = g {rnd.choice('uv')} in"])

    def operand(depth):
        use = rnd.choice(["second k u", "second k v", "second k 2", "add k u", "k"])
        return f"({package(depth)} {use})"

    def leaf():
        return rnd.choice(["pos u", "pos v", "below u v", "below 1 u", "True", "False"])

    comparisons = []
    for _ in range(rnd.choice([1, 1, 1, 2])):
        sides = [operand(1), rnd.choice(["u", "v", "3", operand(0)])]
        rnd.shuffle(sides)
        comparisons.append(" <= ".join(sides))
    test = " && ".join(comparisons)
    kind = rnd.random()
    if kind < 0.2:
        body = f"eif {test} then {number()} else {number()}"
    elif kind < 0.4:
        body = f"(if {test} then (fun z -> {leaf()}) else (fun z -> {leaf()})) v"
    else:
        body = f"if {test} then {leaf()} else {leaf()}"
    return f"{PRELUDE}let f = fun u v ->\n  {body}\n"
