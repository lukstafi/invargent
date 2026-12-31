"""An open integer, also one converted to `num`, whose constant bound is a fraction,
beside bounds by multiples of the parameters (#1474)."""


def program(rnd):
    factor = rnd.choice([2, 2, 3, 3, 4])
    limit = rnd.choice([k for k in range(-5, 9) if k % factor])
    above = rnd.random() < 0.6
    converted = rnd.random() < 0.5
    externals = {}

    def demand(low, high):
        """`low <= high`, both of the form (coefficient, variable or None)."""
        if not above:
            low, high = high, low
        if not converted:
            low, high = (f"{k} * {v}" if v and k != 1 else v or (str(k) if k >= 0 else f"0 - {-k}")
                         for k, v in (low, high))
            return f"assert num {low} <= {high}; "
        sides = [(k, v, index) for (k, v), index in zip((low, high), "xy")]
        indices = [index for _, v, index in sides if v]
        terms = " ≤ ".join(f"{k} {index}" if v else str(k) for k, v, index in sides)
        name = externals.setdefault(
            f"∀{', '.join(indices)}[{terms}]. {' → '.join('Num ' + i for i in indices)} → () = "
            f"\"fun {' '.join('_' for _ in indices)} -> ()\"", f"demand{len(externals)}")
        return f"{name} {' '.join(v for _, v, _ in sides if v)}; "

    def times(name, *factors):
        return rnd.choice(factors), name

    demands = [demand((factor, "x"), (limit, None)),
               demand(times("x", 1, 1, 2, 3), times("v", 1, 2, 2, 3)),
               demand(times("u", 1, 1, 2, 3), times("x", 1, 1, 2, 3))]
    if rnd.random() < 0.4:
        demands.append(demand(times(rnd.choice("uv"), 1, 2, 3), times("x", 1, 2, 3)))
    rnd.shuffle(demands)
    if rnd.random() < 0.7:
        demands.append(rnd.choice(demands))
    prelude = 'external let any : ∀n. () → Integer n = "fun _ -> 1"\n'
    if converted:
        prelude += 'external let to_num : ∀n. Integer n → Num n = "float_of_int"\n'
        prelude += "".join(f"external let {name} : {rest}\n" for rest, name in externals.items())
    value = "(to_num (any ()))" if converted else "(any ())"
    return prelude + f"let f = fun u v -> (fun x -> {''.join(demands)}True) {value}\n"
