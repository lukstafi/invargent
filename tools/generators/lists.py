"""Recursions over lists indexed by `num`, whose constructors take integer or
rational lengths and add 1, 2 or 1/2 (#1394)."""

import re

PRELUDE = """\
datatype L : type * num
datacons LN : ∀a. L (a, 0)
datacons LC : ∀n, a [0≤n]. a * L (a, n) ⟶ L (a, n+1)
datatype R : type * num
datacons RN : ∀a. R (a, 0)
datacons RC : {step}
external let some : ∀a. Bool → ∃x[0 ≤ x]. L (a, x) = "fun _ -> assert false"
external let dbl : ∀x, a. L (a, x) → L (a, 2 x) = "fun l -> l"
external let cat : ∀x, y, a. L (a, x) → L (a, y) → L (a, x + y) = "fun l m -> l"
external let long : ∀n, a. L (a, n) → Bool = "fun _ -> true"
"""
STEPS = ["∀x, a [0≤x]. a * R (a, x) ⟶ R (a, x+1)",
         "∀n, a [0≤n]. a * R (a, n) ⟶ R (a, n+2)",
         "∀x, a [0≤x]. a * R (a, x) ⟶ R (a, x+1/2)"]


def atom(text):
    return text if re.fullmatch(r"\w+", text) else f"({text})"


def program(rnd):
    family, result = rnd.choice("LLLR"), rnd.choice("LLLR")
    nil, cons = f"{result}N", f"{result}C"
    count = rnd.choice([1, 1, 2, 2, 3])
    package = rnd.random() < 0.45
    curried = (count == 1 or not package) and rnd.choice([True, False]) and not package
    params = ["l", "m", "p"][:count]

    def call(first, others):
        if curried:
            return " ".join(["f", first, *map(atom, others)])
        return f"f ({', '.join([first, *others])})"

    def leaf(head):
        """An arm without a recursive call. `head` is an element in scope."""
        lists = ["l", "l", *params] + ([nil] if rnd.random() < 0.2 else [])
        if rnd.random() < 0.25:
            if head == "x" or rnd.random() < 0.3:
                return f"{cons} ({head}, {rnd.choice(params)})"
        elif rnd.random() < 0.06:
            return rnd.choice([f"dbl {params[0]}", f"cat {params[0]} {params[-1]}",
                               f"LC ({head}, dbl {params[0]})"])
        return rnd.choice(lists)

    def argument(param):
        kind = rnd.random()
        if kind < 0.6:
            return param
        if kind < 0.8:
            return rnd.choice(params)
        if kind < 0.95:
            return f"{cons} (x, {rnd.choice(params)})"
        return f"dbl {param}"

    def recursion():
        first, others = "xs", [argument(param) for param in params]
        if family == result and rnd.random() < 0.3:
            first, others[0] = others[0], first
        again = call(atom(first) if curried else first, others)
        kind = rnd.random()
        if not package:
            return (again if kind < 0.2 else f"{cons} (x, {again})" if kind < 0.85
                    else f"{cons} (x, {cons} (x, {again}))")
        body = ("r" if kind < 0.15 else f"{cons} (x, r)" if kind < 0.8
                else f"{cons} (x, {cons} (x, r))")
        text = f"let r = {again} in {body}"
        if rnd.random() < 0.25:
            text = f"eif {rnd.choice(['x <= 3', 'x <= 5'])} then {text} else {leaf('x')}"
        return text

    def arm(pattern, body):
        if curried:
            return f"{pattern} -> (fun {' '.join(params)} -> {body})"
        return f"{', '.join([pattern, *params])} -> {body}"

    arms = [arm(f"{family}N", leaf("1")),
            arm(f"{family}C (x, xs)", recursion() if rnd.random() < 0.9 else leaf("x"))]
    if rnd.random() < 0.25:
        arms.reverse()
    source = f"let rec f = {'efunction' if package else 'function'} {' | '.join(arms)}\n"
    if rnd.random() < 0.15:
        source += "let g = fun u -> " + rnd.choice([
            f"let r = some u in {call(f'{family}N', ['r'] * count)}",
            call(f"{family}N", [f"{cons} (1, {nil})"] * count)]) + "\n"
    return PRELUDE.format(step=rnd.choice(STEPS)) + source
