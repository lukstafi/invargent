"""Recursive functions, local and toplevel, whose arms return values of different or hidden types (#1424)."""

PRELUDE = """\
datatype Arm
datacons A : Arm
datacons B : Arm
datacons C : Arm
datatype Input
datacons Hide : ∀a. a ⟶ Input
datacons Again : Input
external let some : ∀a. Bool → a = "fun _ -> assert false"
"""


def program(rnd):
    local = rnd.random() < 0.6
    functions = []  # The name of each, and whether it takes an Input.
    chain = ""
    # Many programs have one type for all numbers, so that some types are not hidden.
    values = rnd.choice([["True", "1"], ["1", "2"], ["1", "2", "True", "some True"], ["A", "1", "(1, True)"]])

    def call(name, hides):
        arguments = ["Hide 1", "Hide True", "Hide A", "Again"] if hides else ["A", "B", "C"]
        text = f"{name} {rnd.choice([f'({a})' if ' ' in a else a for a in arguments])}"
        return rnd.choice([text, text, f"(let r = {text} in r)"])

    for name in "ghk"[:rnd.choice([1, 1, 2, 2, 3])]:
        hides = rnd.random() < 0.4
        recursive = rnd.random() < 0.8

        def arm(self_call=0.45):
            if recursive and rnd.random() < self_call:
                return call(name, hides)
            if functions and rnd.random() < 0.4:
                return call(*rnd.choice(functions))
            return rnd.choice(values + (["u"] if local else []))

        if hides:
            first = rnd.choice(["x", "x", "x", "(x, 1)", arm(0)])
            arms = f"Hide x -> {first} | Again -> {arm(0.8)}"
        else:
            arms = f"A -> {arm(0)} | B -> {arm(0.2)} | C -> {arm(0.7)}"
        chain += f"let {'rec ' if recursive else ''}{name} = efunction {arms}{' in' if local else ''}\n"
        functions.append((name, hides))
    last = functions[-1][0]
    return f"{PRELUDE}let f = fun u ->\n{chain}{last}\n" if local else PRELUDE + chain
