"""Local functions that call each other, have a second name or stand in a named
pair, and that one or both arms of a comparison call (#1470)."""

PRELUDE = """\
external let below : ∀m, n[m ≤ n]. Integer m → Integer n → () = "fun _ _ -> ()"
external let need_pos : ∀n[1 ≤ n]. Integer n → () = "fun _ -> ()"
"""


def program(rnd):
    numbers, functions = ["k", "m"], []  # What is in scope.
    made = 0

    def fresh(letter):
        nonlocal made
        made += 1
        return f"{letter}{made}"

    def number(near=None):
        kind = rnd.random()
        if kind < 0.1:
            return str(rnd.randrange(1, 4))
        name = near if near and kind < 0.8 else rnd.choice(numbers)
        return f"({name} + {rnd.randrange(1, 3)})" if kind > 0.92 else name

    def need(near):
        kind = rnd.random()
        if kind < 0.55:
            return f"need_pos {near}"
        if kind < 0.75:
            return f"need_pos ({near} + {rnd.randrange(1, 3)})"
        return f"below {rnd.randrange(3)} {near}" if kind < 0.92 else f"below {near} {number()}"

    def use(near):
        if functions and rnd.random() < 0.9:
            # The last function is often the end of a chain.
            name = functions[-1] if rnd.random() < 0.7 else rnd.choice(functions)
            return f"{name} {number(near)}"
        return need(near)

    def function():
        kind = rnd.random()
        if functions and kind < 0.2:
            return rnd.choice(functions)
        name = fresh("j")
        text = f"{rnd.choice(functions)} {name}" if functions and kind < 0.65 else need(name)
        if rnd.random() < 0.1:
            text = f"(if {rnd.randrange(3)} <= {name} then {text} else ())"
        return f"(fun {name} -> {text})"

    def bind(pattern, value, rest):
        if rnd.random() < 0.3:
            return f"(match {value} with {pattern} -> {rest})"
        return f"(let {pattern} = {value} in {rest})"

    def body(depth, near):
        near = near or "k"
        if depth <= 0:
            return use(near) if rnd.random() < 0.92 else f"({use(near)}; {use(near)})"
        kind = rnd.random()
        if functions and kind < 0.45:
            name = rnd.choice(numbers)
            low = rnd.randrange(1, 4)
            test = f"{low} <= {name}" if rnd.random() < 0.85 else f"{name} <= {low}"
            other = "()"
            if rnd.random() < 0.5:
                other = f"{rnd.choice(functions)} {rnd.randrange(4)}" if rnd.random() < 0.7 \
                    else body(depth - 1, None)
            return f"(if {test} then {body(depth - 1, name)} else {other})"
        if kind < 0.5:
            name, value = fresh("x"), f"{number()} + 1"
            numbers.append(name)
            text = f"(let {name} = {value} in {body(depth - 1, near)})"
            numbers.pop()
            return text
        name, value = fresh("h"), function()
        kind = rnd.random()
        if kind < 0.3:
            pair, tuple_ = fresh("p"), f"({value}, {number()})"
            functions.append(name)
            rest = body(depth - 1, near)
            functions.pop()
            return bind(pair, tuple_, bind(f"({name}, _)", pair, rest))
        functions.append(name)
        rest = body(depth - 1, near)
        functions.pop()
        return bind(name, value, rest)

    return f"{PRELUDE}let rec g = fun k m -> {body(rnd.choice([3, 3, 4, 5]), None)}\n"
