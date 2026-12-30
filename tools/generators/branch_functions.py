"""Local functions bound inside and outside the branches that call them, in pairs
and under other `let` bindings, whose bodies need bounds on numbers (#1423)."""

PRELUDE = """\
external let below : ∀m, n[m ≤ n]. Integer m → Integer n → () = "fun _ _ -> ()"
external let need_pos : ∀n[1 ≤ n]. Integer n → () = "fun _ -> ()"
external let any : ∀n. () → Integer n = "fun _ -> 1"
"""


def program(rnd):
    numbers, functions = ["k", "m"], []  # What is in scope.
    tested = []  # The variables that the branches around an expression compare.
    made = 0

    def fresh(letter):
        nonlocal made
        made += 1
        return f"{letter}{made}"

    def number():
        kind = rnd.random()
        if kind < 0.05:
            return str(rnd.randrange(4))
        name = tested[-1] if tested and kind < 0.75 else rnd.choice(numbers)
        return f"({name} + {rnd.randrange(1, 3)})" if kind > 0.9 else name

    def need(name):
        kind = rnd.random()
        if kind < 0.4:
            return f"need_pos {name}"
        if kind < 0.65:
            return f"need_pos ({name} + {rnd.randrange(1, 3)})"
        return f"below {rnd.randrange(3)} {name}" if kind < 0.85 else f"below {name} {number()}"

    def use():
        if functions and rnd.random() < 0.9:
            return f"{rnd.choice(functions)} {number()}"
        return need(number())

    def test():
        name = tested[-1]
        others = [other for other in numbers if other != name]
        return rnd.choice([f"{rnd.randrange(1, 4)} <= {name}"] * 4 +
                          [f"{name} <= {rnd.randrange(3)}", f"{rnd.choice(others)} <= {name}"])

    def function():
        name = fresh("j")
        kind = rnd.random()
        if kind < 0.75:
            text = need(name)
        elif kind < 0.9:
            other = rnd.choice(["()", "()", "assert false"])
            text = f"(if {rnd.randrange(3)} <= {name} then {need(name)} else {other})"
        else:
            text = need(number())
        return f"(fun {name} -> {text})"

    def body(depth):
        kind = rnd.random()
        if depth <= 0:
            return use() if kind < 0.85 else f"({use()}; {use()})"
        if kind < (0.5 if functions else 0.3):
            tested.append(rnd.choice([name for name in numbers if name not in tested] or numbers))
            then, condition = body(depth - 1), test()
            tested.pop()
            other = "()" if rnd.random() < 0.8 else use()
            return f"(if {condition} then {then} else {other})"
        if kind < (0.6 if functions else 0.4):
            name, value = fresh("x"), rnd.choice([f"{number()} + 1", number(), "any ()"])
            numbers.append(name)
            text = f"(let {name} = {value} in {body(depth - 1)})"
            numbers.pop()
            return text
        name, value = fresh("h"), function()
        pattern = name
        kind = rnd.random()
        if kind < 0.25:
            pattern, value = rnd.choice([(f"({name}, _)", f"({value}, ())"),
                                         (f"(_, {name})", f"({number()}, {value})")])
        elif kind < 0.5:
            value = f"(let {fresh('u')} = {rnd.choice(['()', number()])} in {value})"
        functions.append(name)
        text = f"(let {pattern} = {value} in {body(depth - 1)})"
        functions.pop()
        return text

    return f"{PRELUDE}let rec g = fun k m -> {body(rnd.choice([2, 2, 3, 3, 4]))}\n"
