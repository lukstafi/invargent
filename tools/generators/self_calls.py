"""Local functions that return their own package, or one whose type a later use tells (#1424)."""

PRELUDE = """\
external let below : ∀m, n[m ≤ n]. Integer m → Integer n → Bool = "fun _ _ -> true"
external let some : ∀a. Bool → a = "fun _ -> assert false"
"""


def program(rnd):
    pair = rnd.random() < 0.6
    functions = []  # The name of each, and whether it takes the parameter y.
    chain = ""

    def result(text):
        """The result of a call: as it is, bound by a let, or unpacked."""
        if pair and rnd.random() < 0.15:
            return f"(let z, m = {text} in ({rnd.choice(['z', 'u'])}, m))"
        return rnd.choice([text, text, text, f"(let r = {text} in r)"])

    def argument(takes_y, own):
        value = rnd.choice(["u", "u", "u", "v", "1"] + (["y"] * 3 if own else []))
        return f"{value} " if takes_y else ""

    def leaf(own):
        number = rnd.randrange(1, 6)
        if not pair:
            return rnd.choice([str(number)] * 6 + ["u", "some True"])
        return f"({rnd.choice(['u', 'v'] + ['y'] * 4 if own else ['u', 'u', 'v'])}, {number})"

    for name in "abcd"[:rnd.choice([2, 2, 3, 3, 4])]:
        own = pair and rnd.random() < 0.5
        recursive = rnd.random() < 0.6

        def arm(self_call):
            if self_call and recursive and rnd.random() < 0.5:
                return result(f"{name} {'y ' if own else ''}{rnd.choice(['True', 'False'])}")
            if functions and rnd.random() < 0.75:
                callee, takes_y = rnd.choice(functions[-2:])
                return result(f"{callee} {argument(takes_y, own)}{rnd.choice(['True', 'False'])}")
            return leaf(own)

        chain += (f"let {'rec ' if recursive else ''}{name} = {'fun y -> ' if own else ''}"
                  f"efunction True -> {arm(False)} | False -> {arm(True)} in\n  ")
        functions.append((name, own))
    name, own = functions[-1]
    last = name + (" u" if own else "")
    results = [name, name, f"{last} True"]
    if pair:
        results += [f"let z, s = {last} True in below s 5", f"let z, s = {last} False in (s, z)"]
    else:
        results += [f"let s = {last} True in s + 1", f"let s = {last} True in below 1 s"]
    return f"{PRELUDE}let f = fun u v ->\n  {chain}{rnd.choice(results)}\n"
