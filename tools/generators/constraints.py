"""Uses of constructors with written constraints, of functions with guards and of
existential types, and matches with arms that may be unable to match (#987)."""


def program(rnd):
    small = lambda: rnd.randrange(-1, 6)
    top = rnd.randrange(2, 9)
    # What the program writes in the type of [Mk]: a definition of the index of the
    # result, a requirement on the argument, or both.
    define = rnd.choice(["j = i", f"j = i + {top}", "j = 2 i", "2 j = i", f"j = min(i, {top})",
                         f"j = max(i, {top})", f"i = min(j, {top})", "j ≤ i ∧ i ≤ j",
                         "Integer j = Integer (i + 1)", f"j ≤ i + {top}", "i ≤ j"])
    require = rnd.choice(["", "", "0 ≤ i", f"i ≤ {top}", f"0 ≤ i ∧ i ≤ {top}", "i ≤ -1"])
    # The two marks of generated equations: a term as the index, and a [num] index of an int.
    sort = rnd.choice(["int", "int", "num"])
    index = rnd.choice(["i", "i + 1", str(small()), "i"])
    plain = f"[{require}]" if require else ""
    wrap = rnd.choice(["b = a", "(b, b) = (a, a)", "b = (a, Bool)", "a = Bool ∧ b = a", "a = b ∧ b = Bool"])
    lines = [
        "datatype R : int",
        f"datacons Mk : ∀i, j[{' ∧ '.join(filter(None, [require, define]))}]. Integer i ⟶ R j",
        f"datatype P : {sort}",
        f"datacons Plain : ∀i{plain}. Integer i ⟶ P ({index})",
        "datatype O : type",
        f"datacons Wrap : ∀a, b[{wrap}]. a ⟶ O b",
        "datatype Tag : type",
        "datacons A : Tag Bool",
        "datacons B : Tag String",
        "datacons C : ∀a[a = Bool]. Tag a",
        "datacons D : ∀a. Tag a",
        f'external let r : ∀j[{small()} ≤ j]. R j → Bool = "fun _ -> true"',
        f'external let p : ∀i[i ≤ {small()}]. P i → Bool = "fun _ -> true"',
        f'external let g : ∀i[{small()} ≤ i]. Integer i → Bool = "fun _ -> true"',
        f'external let app : ∀i[i ≤ {top}]. (Integer i → Bool) → Integer i → Bool = "fun f x -> f x"',
        f'external let o : O {rnd.choice(["Bool", "Bool", "String", "(Bool, Bool)"])} → Bool = "fun _ -> true"',
        'external let both : ∀a. Tag a → (Tag a, Tag a) = "fun x -> (x, x)"',
        f'external let e : ∀i. Integer i → ∃k[i ≤ k ∧ k ≤ i + {rnd.randrange(3)}]. Integer k = "fun x -> x"',
    ]

    def num():
        return rnd.choice(["x", "x", "(x + 1)", f"({small()})", "(e x)"])

    def boolean(depth):
        """A Bool in the scope of an integer [x] and a tag [t]."""
        kind = rnd.randrange(11 if depth else 7)
        if kind == 0:
            return f"r (Mk {num()})"
        if kind == 1:
            return f"p (Plain {num()})"
        if kind == 2:
            return f"g {num()}"
        if kind == 3:
            return f"app g {num()}"
        if kind == 4:
            return f"o (Wrap {rnd.choice(['True'] * 5 + ['x'])})"
        if kind == 5:
            return rnd.choice(["True", "False"])
        if kind == 6:
            return f"(match Mk {num()} with Mk y -> g y)"
        if kind == 7:
            return f"(let y = {boolean(depth - 1)} in {boolean(depth - 1)})"
        if kind == 8:
            tag = rnd.choice(["t"] * 6 + ["B", "A", "D"])
            arms = rnd.sample("ABCD", rnd.randint(1, 3))
            if rnd.random() < 0.5:
                arms.append("_")
            return f"(match {tag} with " + " | ".join(f"{arm} -> {boolean(depth - 1)}" for arm in arms) + ")"
        if kind == 9:
            pair = rnd.choice(["both t"] * 3 + ["both B", "(B, t)", "(B, A)"])
            fields = rnd.choice("ABCD_"), rnd.choice("ABCD_")
            return f"(match {pair} with ({', '.join(fields)}) -> {boolean(depth - 1)} | _ -> {boolean(depth - 1)})"
        return f"(match {num()} with z when {small()} <= z -> {boolean(depth - 1)} | _ -> {boolean(depth - 1)})"

    scheme = rnd.choice(["", "", f" : ∀a, i[{small()} ≤ i]. Integer i → Tag a → Bool"])
    lines.append(f"let f{scheme} = fun x t -> {boolean(rnd.choice([0, 1, 1, 2]))}")
    if rnd.random() < 0.4:
        lines.append(f"let h : ∀i[0 ≤ i]. Integer i → ∃k[{rnd.choice(['i ≤ k', 'k ≤ i', 'k = i + 1'])}]. Integer k ="
                     f" fun x -> {rnd.choice(['x', '(x + 1)', '(e x)'])}")
    return "\n".join(lines) + "\n"
