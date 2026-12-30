"""Integers that the program leaves open between bounds with coefficients, so that a
bound can be a fraction and a gap can hold no integer (#1427)."""

PRELUDE = """\
external let any : ∀n. () → Integer n = "fun _ -> 1"
external let half : ∀n. Integer n → ∃k[2 k ≤ n ∧ n ≤ 2 k + 1]. Integer k = "fun n -> n asr 1"
"""


def program(rnd):
    params = rnd.choice(["u", "u", "u", "uv"])
    opened = rnd.choice(["x", "x", "xy"])

    def scaled(name):
        factor = rnd.choice([1, 1, 1, 2, 2, 3])
        return name if factor == 1 else f"{factor} * {name}"

    def bound(name):
        other = rnd.random()
        if other < 0.55:
            term = str(rnd.randrange(8))
        elif other < 0.9:
            term = scaled(rnd.choice(params))
        else:
            term = scaled(rnd.choice(opened))
        sides = [scaled(name), term]
        rnd.shuffle(sides)
        return " <= ".join(sides)

    def asserts(least, most):
        return "".join(f"assert num {bound(rnd.choice(opened))}; "
                       for _ in range(rnd.randint(least, most)))

    values = [rnd.choice(["(any ())"] * 5 + [f"(half {rnd.choice(params)})"]) for _ in opened]
    body = f"(fun {' '.join(opened)} -> {asserts(2, 4)}True) {' '.join(values)}"
    if rnd.random() < 0.25:
        guard = f"{scaled('z')} <= {rnd.randrange(8)}"
        body = f"match {rnd.choice(params)} with z when {guard} -> {body} | _ -> False"
    scheme = ""
    if rnd.random() < 0.2:
        names = "nm"[:len(params)]
        factor, limit = rnd.randint(1, 3), rnd.randrange(8)
        scheme = (f" : ∀{', '.join(names)}[{factor} n ≤ {limit}]. "
                  f"{' → '.join(f'Integer {name}' for name in names)} → Bool")
    return PRELUDE + f"let f{scheme} = fun {' '.join(params)} -> {body}\n"
