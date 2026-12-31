"""Local functions that return each other's packages, with bounds on the result of a
direct call, so that the search often starts again (#1471)."""

PRELUDE = """\
external let below : ∀m, n[m ≤ n]. Integer m → Integer n → Bool = "fun _ _ -> true"
datatype Tag : type * type
datacons Left : ∀a. a ⟶ Tag (a, Bool)
datacons Right : ∀a. a ⟶ Tag (Bool, a)
"""


def program(rnd):
    values = ["x", "y"]
    chain, functions = "", []
    pairs = rnd.random() < 0.25

    def leaf(own):
        number = str(rnd.randrange(1, 5))
        value = rnd.choice(values + ["w"] * 3 if own else values)
        if pairs:
            return f"({value}, {number})"
        return rnd.choice([number] * 5 + [value])

    def call(own):
        name, takes = rnd.choice(functions[-1:] * 2 + functions)
        argument = rnd.choice(values + (["w"] * 2 if own else [])) + " " if takes else ""
        text = f"{name} {argument}{rnd.choice(['True', 'False'])}"
        return rnd.choice([text] * 3 + [f"(let z = {text} in z)"])

    for name in "ghk"[:rnd.choice([1, 2, 2, 2, 3])]:
        recursive, own = rnd.random() < 0.6, rnd.random() < 0.2

        def arm(last=False):
            if last and recursive and rnd.random() < 0.7:
                return f"{name} {'w ' if own else ''}True"
            return call(own) if functions and rnd.random() < 0.7 else leaf(own)

        tagged = rnd.random() < 0.15
        choice = (f"(match {rnd.choice(values)} with Left _ -> {arm()} | Right _ -> {arm()})"
                  if tagged else arm())
        chain += (f"let {'rec ' if recursive else ''}{name} = {'fun w -> ' if own else ''}"
                  f"efunction True -> {choice} | False -> {arm(True)} in\n  ")
        functions.append((name, own))

    def bound(result):
        ends = [result, rnd.choice([str(rnd.randrange(0, 6))] * 4 + values)]
        if rnd.random() < 0.35:
            ends.reverse()
        return f"below {ends[0]} {ends[1]}"

    checks = []
    for result in "rs"[:rnd.choice([1, 1, 1, 2])]:
        pattern = f"({rnd.choice('_ab')}, {result})" if pairs else result
        chain += f"let {pattern} = {call(False)} in\n  "
        checks += [bound(result) for _ in range(rnd.choice([1, 1, 2]))]
    for check in checks[:-1]:
        chain += f"let _ = {check} in\n  "
    end = rnd.choice([checks[-1]] * 4 + [f"(let _ = {checks[-1]} in {functions[-1][0]})"])
    return f"{PRELUDE}let f = fun x y ->\n  {chain}{end}\n"
