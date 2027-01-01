"""Local functions that compare their argument, each called in several branches with
arguments that may reach different arms (#1519). Some stand in a pair, and some
compare the result of another local function. Some branches name a function, or
have a closure that calls it, without running it. Some tests overlap, and some are
conjunctions."""

PRELUDE = """\
external let need_pos : ∀n[1 ≤ n]. Integer n → () = "fun _ -> ()"
external let arm : ∀n. Integer n → () = "fun _ -> ()"
external let use : ∀n. Integer n → () = "fun _ -> ()"
"""


def program(rnd):
    functions = []  # What is in scope.
    same = rnd.random() < 0.3  # Whether a local identity function is.
    made = {"h": 0, "j": 0, "arm": 0}

    def fresh(letter):
        made[letter] += 1
        return f"{letter}{made[letter]}"

    def leaf(name):
        kind = rnd.random()
        if kind < 0.15:
            return f"need_pos {name}"
        if functions and kind < 0.4:
            return f"{rnd.choice(functions)} {name}"
        made["arm"] += 1
        return f"arm {made['arm']}"

    def arms(name, depth=0):
        if depth == 2 or rnd.random() < (0.1, 0.75)[depth]:
            return leaf(name)
        bound, tested = str(rnd.randrange(4)), name
        if same and rnd.random() < 0.5:
            bound, tested = rnd.choice([(f"(same {bound})", name), (bound, f"(same {name})")])
        test = f"{bound} <= {tested}" if rnd.random() < 0.6 else f"{tested} <= {bound}"
        return f"(if {test} then {arms(name, depth + 1)} else {arms(name, depth + 1)})"

    def call():
        if same and rnd.random() < 0.15:
            return f"use (same {rnd.choice(['k', *'0123'])})"
        function, argument = rnd.choice(functions[-2:]), rnd.choice(["k", "k", *"00123445"])
        if rnd.random() < 0.15:
            closure = f"(fun i -> {function} {argument})"
            return rnd.choice([
                f"(let (_, u) = ({function}, ()) in u)",
                f"(let (_, u) = ({closure}, ()) in u)",
                f"(let _ = (let u = 1 in {function}) in ())",
                f"(let v = {function} in ())",
                f"(let v = {closure} in ())",
                f"(let v = {closure} in v 0)",
                f"(let (v, _) = ({function}, ()) in v {argument})",
                f"(let v = (if {rnd.randrange(4)} <= k then {closure} else (fun i -> ())) in "
                f"(if {rnd.randrange(4)} <= k then () else v 0))",
            ])
        return f"{function} {argument}"

    def branches(high):
        if high < 0 or high < 4 and rnd.random() < 0.35:
            return rnd.choices([call(), "()", f"({call()}; {call()})"], [85, 10, 5])[0]
        kind = rnd.random()
        if kind < 0.1:
            first, second = (f"(if {rnd.randrange(high + 1)} <= k then {call()} else ())" for _ in "ab")
            return f"({first}; {second})"
        if kind < 0.18:
            return f"(if {rnd.randrange(high + 1)} <= k && 0 <= 1 then {call()} else {call()})"
        low = high - rnd.randrange(1, 4)
        return f"(if {high} <= k then {call()} else {branches(low)})"

    def body(count):
        if count == 0:
            return branches(rnd.randrange(2, 6))
        def function():
            name = fresh("j")
            return f"(fun {name} -> {arms(name)})"

        value = function()
        name = fresh("h")
        if rnd.random() < 0.2:
            other, second = function(), fresh("h")
            functions.extend([name, second])
            return f"(let ({name}, {second}) = ({value}, {other}) in {body(count - 1)})"
        functions.append(name)
        rest = body(count - 1)
        kind = rnd.random()
        if kind < 0.15:
            return f"(let ({name}, _) = ({value}, k) in {rest})"
        if kind < 0.3:
            return f"(match {value} with {name} -> {rest})"
        return f"(let {name} = {value} in {rest})"

    text = body(rnd.choice([1, 1, 2, 2, 3]))
    if same:
        text = f"(let same = (fun i -> i) in {text})"
    return f"{PRELUDE}let rec g = fun k -> {text}\n"
