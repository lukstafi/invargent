"""Match arms on a tag that fix the types of the parameters of an outer function (#1426)."""

PRELUDE = """\
datatype Tag : type
datacons TBool : Tag Bool
datacons TInt : Tag Int
datacons TPair : ∀a, b. Tag a * Tag b ⟶ Tag (a, b)
datatype Two : type
datacons Two : ∀a. a * a ⟶ Two a
"""
# A value of each type. The index of the tag TBool is Bool, and that of TInt is Int.
VALUES = {
    "Bool": ["True", "False"],
    "Tag Bool": ["TBool"],
    "Tag Int": ["TInt"],
    "(Tag Int, Bool)": ["(TInt, True)"],
    "(Bool, Tag Bool)": ["(True, TBool)"],
    "Integer 1": ["1"],
}


def program(rnd):
    parameters = ["x", "y", "z"][:rnd.choice([1, 2, 2, 2, 3])]
    types = {p: rnd.choice(list(VALUES)) for p in parameters}
    wrong = rnd.random() < 0.15

    def value(kind):
        text = rnd.choice(VALUES[kind])
        if rnd.random() < 0.2:
            text = f"(match True with True -> {text} | False -> {rnd.choice(VALUES[kind])})"
        return text

    def use(parameter):
        kind = types[parameter]
        if wrong and rnd.random() < 0.5:
            kind = rnd.choice(list(VALUES))
        pair = [value(kind), parameter]
        rnd.shuffle(pair)
        return f"let _ = Two ({pair[0]}, {pair[1]}) in "

    patterns = ["TBool", "TInt"] + (["TPair (_, _)"] if rnd.random() < 0.2 else [])
    rnd.shuffle(patterns)
    uses = {pattern: "" for pattern in patterns}
    for parameter in parameters:
        for pattern in rnd.sample(patterns, rnd.choice([0, 1, 1, 1, 2])):
            uses[pattern] += use(parameter)
    result = rnd.choice(["0", "0", "s", "True"])
    arms = " | ".join(f"{pattern} -> ({uses[pattern]}{result})" for pattern in patterns)
    recursive = "rec " if rnd.random() < 0.9 else ""
    body = rnd.choice(["m TInt", "m TInt", "m TBool", "m", "(m TBool, m TInt)"])
    if rnd.random() < 0.2:
        body = use(rnd.choice(parameters)) + body
    return (f"{PRELUDE}let f = fun {' '.join(parameters)} ->\n"
            f"  let {recursive}m = fun s -> (match s with {arms}) in\n  {body}\n")
