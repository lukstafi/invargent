"""Two chains with ground hypotheses in two branches, without the unary wrapper.

Round 23 wraps every source node in a unary symbol, because a hypothesis side
may be a bare variable there. The paper's reduction takes ground hypotheses
and drops the wrapper: endpoints are the hypothesis sides themselves, each
midpoint is a constant, and the goal terms enter the lists unwrapped. This
script builds that instance, replays certificates on it, and searches small
instances for answers.

Terms and conversions are those of round-23-two-rigid.py.
"""
from importlib.util import module_from_spec, spec_from_file_location
from itertools import product
from pathlib import Path

HERE = Path(__file__).resolve().parent


def sibling(name, file):
    spec = spec_from_file_location(name, HERE / file)
    mod = module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


chains = sibling('chains', 'round-24-two-branches.py')
rigid, t, V, F = chains.rigid, chains.t, chains.V, chains.F
NIL = F(('nil',))


def cons(i):
    return ('cons', i)


def edges(systems):
    """The two endpoints of every edge: two per hypothesis, then the end edge."""
    result = []
    for i, (rules, (_, target)) in enumerate(systems):
        assert all(not t.variables(side) for rule in rules for side in rule)
        own = []
        for j, (l, r) in enumerate(rules):
            mid = F(('mid', i, j))
            own.extend([(l, mid), (mid, r)])
        own.append((F(cons(i), target, NIL), NIL))
        result.append(own)
    return result


def protected_coordinates(systems, sides, i):
    data = list(map(V, rigid.data_names(systems)))
    scoped = [j for j, side in enumerate(sides) if side != sides[i] or j < i]
    return [*data, *(V((p, j)) for j in scoped for p in ('Y', 'Z'))]


def branches(systems, sides, *, protected=True):
    rows = []
    for row in (0, 1):
        premise, conclusion = [], []
        for i, own in enumerate(edges(systems)):
            payload = protected_coordinates(systems, sides, i) if protected else []
            for edge, pair in enumerate(own):
                marker = F(('mark', i, edge), *payload)
                premise.extend((V(rigid.slot(i, edge, k)), v if sides[i] == row else marker)
                               for k, v in enumerate(pair))
            y, z = V(('Y', i)), V(('Z', i))
            start = systems[i][1][0]
            conclusion.append((y, F(cons(i), start, z) if sides[i] == row else z))
        rows.append((premise, conclusion))
    return rows


def certificate(systems, theta, paths):
    """The answer of the forward proof. paths[i] lists (position, rule, direction)."""
    answer = [(V(x), theta[x]) for x in rigid.data_names(systems)]
    for i, ((rules, (start, end)), path) in enumerate(zip(systems, paths)):
        heads = []
        value = t.once(start, theta)
        for pos, j, sign in path:
            lhs, rhs = rules[j] if sign == 1 else reversed(rules[j])
            here = value
            for k in pos:
                here = here[1 + k]
            assert here == lhs
            hops = [(2*j, 0, 1), (2*j + 1, 0, 1)] if sign == 1 else [(2*j + 1, 1, 0), (2*j, 1, 0)]
            for edge, before, after in hops:
                heads.append(tuple(rigid.context(value, list(pos), V(rigid.slot(i, edge, k)))
                                   for k in (before, after)))
            value = rigid.context(value, list(pos), rhs)
        assert value == t.once(end, theta)
        last = 2*len(rules)
        y, z = V(rigid.slot(i, last, 0)), V(rigid.slot(i, last, 1))
        for h, k in reversed(heads):
            y, z = F(cons(i), h, y), F(cons(i), k, z)
        answer.extend([(V(('Y', i)), y), (V(('Z', i)), z)])
    return answer


def project(term, systems, base):
    """The projection of the converse: source symbols stay, a list projects to
    its tail, and a midpoint or marker projects to its hypothesis's left side."""
    op = term[0]
    if isinstance(op, str):
        return F(op, *(project(c, systems, base) for c in term[1:]))
    if op[0] == 'cons':
        return project(term[2], systems, base)
    if op[0] == 'nil':
        return base
    _, i, j = op
    rules = systems[i][0]
    if op[0] == 'mark' and j == 2*len(rules):
        return base
    return rules[j if op[0] == 'mid' else j // 2][0]


def terms_by_size(limit):
    """A pool: all terms with at most `limit` nodes."""
    def pool(symbols, leaves):
        by_size = {1: [*leaves, *(F(s) for s, n in symbols if n == 0)]}
        def fill(left, places):
            if places == 1:
                yield from ((c,) for c in by_size.get(left, ()))
                return
            for first in range(1, left - places + 2):
                for c in by_size.get(first, ()):
                    for rest in fill(left - first, places - 1):
                        yield (c, *rest)
        for size in range(2, limit + 1):
            by_size[size] = [F(symbol, *children) for symbol, arity in symbols if arity
                             for children in fill(size - 1, arity)]
        return [term for size in sorted(by_size) for term in by_size[size]]
    return pool


def lists(limit):
    """A pool: lists of at most `limit` heads, built with one list symbol. Heads
    and the tail are parameters or constants."""
    def pool(symbols, leaves):
        atoms = [*leaves, *(F(s) for s, n in symbols if n == 0)]
        found = []
        for symbol, _ in symbols:
            if symbol[0] == 'cons':
                layer = atoms
                for _ in range(limit):
                    layer = [F(symbol, h, rest) for h in atoms for rest in layer]
                    found.extend(layer)
        return atoms + found
    return pool


def subterms(term):
    yield term
    if not t.is_var(term):
        for c in term[1:]:
            yield from subterms(c)


def search(systems, proofs, *, data=terms_by_size(3), protected=True):
    """Every answer of the instance for two rigid equations, one per group,
    with data from the pool `data` and proof coordinates from the pool
    `proofs`, over the instance's symbols, with distinct parameters for the
    slots and one further parameter. Returns the answers and the number of
    pairs (Y_i, Z_i) that satisfy the conclusion of the row that checks i.

    With protected coordinates, a proof coordinate of i may mention only the
    slots of i. A slot of the other rigid equation has, in one row, a marker
    that contains the coordinate, so unification fails on the occurs check.
    The same holds for a slot in a data coordinate. Without protected
    coordinates every slot is allowed in a proof coordinate.
    """
    assert len(systems) == 2
    sides = [0, 1]
    rows = branches(systems, sides, protected=protected)
    names = rigid.data_names(systems)
    all_edges = edges(systems)
    symbols = {}
    for prem, conc in rows:
        for l, r in prem + conc:
            for node in (*subterms(l), *subterms(r)):
                if not t.is_var(node):
                    symbols[node[0]] = len(node) - 1
    ranked = sorted(symbols.items(), key=repr)
    free = V('p')
    every = [(j, e, k) for j in (0, 1) for e in range(len(all_edges[j])) for k in (0, 1)]
    pools = [proofs(ranked, [*(V(rigid.slot(*s)) for s in every if not protected or s[0] == i),
                             free]) for i in (0, 1)]
    found, examined = [], 0
    for values in product(data(ranked, [free]) if names else [None], repeat=len(names)):
        theta = dict(zip(names, values))
        endpoint = {rigid.slot(j, e, k): t.once(all_edges[j][e][k], theta) for j, e, k in every}
        passing, always, sometimes = [], [], []
        for i, (rules, (start, _)) in enumerate(systems):
            # The row that checks i gives a slot of i its endpoint. A slot of
            # the other equation has its marker there, and a slot of i has its
            # marker in the other row. Without protected coordinates a marker
            # is a constant. With them it stands for a term that depends on the
            # other proof, and a fresh variable per edge takes its place.
            mark = lambda j, e: V(('edge', j, e)) if protected else F(('mark', j, e))
            here = {rigid.slot(j, e, k): endpoint[rigid.slot(j, e, k)] if j == i else mark(j, e)
                    for j, e, k in every}
            there = {rigid.slot(j, e, k): mark(j, e) if j == i else endpoint[rigid.slot(j, e, k)]
                     for j, e, k in every}
            at_row = {}
            for term in pools[i]:
                at_row.setdefault(t.once(term, here), []).append(term)
            head = t.once(start, theta)
            pairs = [(y, z) for z in pools[i]
                     for y in at_row.get(F(cons(i), head, t.once(z, here)), ())]
            examined += len(pairs)
            passing.append({})
            for y, z in pairs:
                passing[i].setdefault((t.once(y, here), t.once(z, here)), []).append((y, z))
            # Equal with a variable for each marker: equal for every marker.
            equal = {pair for pair in pairs if t.once(pair[0], there) == t.once(pair[1], there)}
            always.append(equal)
            # Otherwise the two sides can agree only if one of them spells out
            # the marker, whose last two arguments are the other proof.
            literal = lambda term: [node for node in subterms(term)
                                    if not t.is_var(node) and node[0][:2] == ('mark', i)]
            sometimes.append([pair for pair in pairs if pair not in equal and protected
                              and (literal(pair[0]) or literal(pair[1]))])
        certain = set(product(*always))
        combinations = set(certain)
        for i in (0, 1):
            for pair in sometimes[i]:
                spelled = {node[-2:] for side in pair for node in subterms(side)
                           if not t.is_var(node) and node[0][:2] == ('mark', i)}
                for key in spelled:
                    for other in passing[1 - i].get(key, ()):
                        combinations.add((pair, other) if i == 0 else (other, pair))
        for choice in combinations:
            answer = [(V(x), theta[x]) for x in names]
            for i, (y, z) in enumerate(choice):
                answer.extend([(V(('Y', i)), y), (V(('Z', i)), z)])
            if t.answer(answer, rows):
                found.append(answer)
            else:
                assert choice not in certain
    return found, examined


def check():
    a, b = F('a'), F('b')
    x = V('x')
    f = lambda l, r: F('f', l, r)

    # The three-constraint system of round 24, with its conversions.
    source = [([(a, b)], (f(x, a), f(b, b))), ([], (x, a)), ([(a, f(a, b))], (x, f(a, b)))]
    paths = [[((0,), 0, 1), ((1,), 0, 1)], [], [((), 0, 1)]]
    systems, data, proofs = chains.colored_proof(source, ['a', 'b'], {'x': a}, paths)
    sides = [0, 0, 1]
    answer = certificate(systems, data, proofs)
    rows = branches(systems, sides)
    assert t.answer(answer, rows)
    spoiled = [(l, NIL if l == V(('Y', 0)) else r) for l, r in answer]
    assert not t.answer(spoiled, rows)
    # A reverse step and a step below the root.
    back = [([(a, b)], (f(b, x), f(a, a))), ([], (x, x))]
    assert t.answer(certificate(back, {'x': a}, [[((0,), 0, -1)], []]), branches(back, [0, 1]))

    # The projection commutes with substitution of arbitrary data.
    odd = {'x': F(cons(0), F(('mark', 1, 0), b), F(('mid', 0, 0)))}
    for term in [x, f(x, a), f(f(x, x), b)]:
        assert project(t.once(term, odd), back, a) == t.once(
            term, {'x': project(odd['x'], back, a)})

    # Markers without arguments let the second proof borrow the first one's slots.
    leak = [([(a, b)], (a, a)), ([], (a, b))]
    pa, pb, pc, pd = [V(rigid.slot(0, j, k)) for j in range(2) for k in range(2)]
    mid = F(('mid', 0, 0))
    y, z = V(rigid.slot(1, 0, 0)), V(rigid.slot(1, 0, 1))
    for h, k in reversed([(a, pa), (pb, mid), (mid, pc), (pd, b)]):
        y, z = F(cons(1), h, y), F(cons(1), k, z)
    good = certificate([leak[0], ([], (a, a))], {}, [[], []])[:2]
    borrowed = good + [(V(('Y', 1)), y), (V(('Z', 1)), z)]
    assert t.answer(borrowed, branches(leak, [0, 1], protected=False))
    assert not t.answer(borrowed, branches(leak, [0, 1]))

    # Searches over all terms of at most six nodes. A goal side that is a bare
    # variable is where round 23 needed the wrapper for a hypothesis side.
    counts = []
    for name, system, solvable in [
            ('x = a and x = a', [([], (x, a)), ([], (x, a))], True),
            ('x = a and x = b', [([], (x, a)), ([], (x, b))], False),
            ('a = x and x = b', [([], (a, x)), ([], (x, b))], False),
            ('a = b', [([], (a, b)), ([], (a, a))], False),
            ('f(x,a) = f(b,x)', [([], (f(x, a), f(b, x))), ([], (x, x))], False)]:
        answers, tried = search(system, terms_by_size(6))
        assert bool(answers) == solvable, name
        for answer in answers:
            theta = {l[1]: project(r, system, a) for l, r in answer if l[1] == 'x'}
            assert all(t.once(s, theta) == t.once(g, theta) for _, (s, g) in system)
        counts.append((len(answers), tried))
    # With a hypothesis the proofs are lists. Take up to four heads.
    solved = [([(a, b)], (a, b)), ([], (a, a))]
    for system, protected, solvable in [(solved, True, True), (leak, True, False),
                                        (leak, False, True)]:
        answers, tried = search(system, lists(4), protected=protected)
        assert bool(answers) == solvable
        counts.append((len(answers), tried))
    assert any(sorted(answer, key=repr) == sorted(borrowed, key=repr) for answer in answers)
    print('Replayed three certificates without the wrapper and rejected a spoiled one.')
    print('Eight searches agree with the source systems. (answers, pairs examined):')
    print(' ', counts)
    print('Markers without arguments admit the borrowed proof, and the search finds it.')


if __name__ == '__main__':
    check()
