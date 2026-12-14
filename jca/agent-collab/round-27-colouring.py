"""Executable verification of Round 27's y = z graph-colouring reduction.

Constructs the exact one-implication reduction from graph 3-colourability with
premise y = z and ground conclusion pin y = G_m, compares the Lean/FSCD palette
and prefix (JCA.Colouring.Pins.reduction) against Round 27's initial-data prefix
(JCA.Colouring.PinsData.reduction) and Round 22's palette, and checks small
colourable and non-colourable graphs against an independent 3-colouring oracle.

Scope and fail-closed boundary of `solve_ground_pins`:
- Reads only the generated equational instance (data, moves, premise, conclusion).
- Accepts only instances whose premise is a single equality y = z between two
  distinct existential outputs after all universal inputs, whose joint unifier
  grounds y and z to the same ground tree G, whose joint-unifiable positions in G
  form an antichain, and where every universal input has a constructor-headed
  conclusion equation. Any input outside this domain raises ValueError.
- Finite tests verify concrete instances over binary and ternary signatures;
  general validity for all finite graphs and arbitrary Kit signatures is proved
  in lean/JCA/Colouring/PinsForward.lean and PinsData.lean.
"""
from collections import defaultdict
from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations, product
from pathlib import Path

if not __debug__:
    raise RuntimeError(
        "round-27-colouring.py requires __debug__ (do not run with -O / PYTHONOPTIMIZE)"
    )

_r27_spec = spec_from_file_location(
    "round27_hist", Path(__file__).with_name("round-27-joint-pins.py")
)
r27 = module_from_spec(_r27_spec)
_r27_spec.loader.exec_module(r27)

pins = r27.pins
inp = r27.inp
V, F = inp.V, inp.F
apply, once, unify = inp.apply, inp.once, inp.unify
is_var, vars_in = inp.trees.is_var, inp.vars_in
map_eqs, subterms = inp.map_eqs, inp.subterms

ARCS = ((0, 1), (0, 2), (1, 0), (1, 2), (2, 0), (2, 1))


def require(cond, message):
    if not cond:
        raise AssertionError(message)


def node_count(term):
    if is_var(term):
        return 1
    return 1 + sum(node_count(child) for child in term[1:])


def written_size(n_vars, premise, conclusion):
    """Exact match to JCA.Colouring.Size.total."""
    eq_nodes = lambda eqs: sum(node_count(l) + node_count(r) for l, r in eqs)
    return n_vars + len(premise) + len(conclusion) + eq_nodes(premise) + eq_nodes(conclusion)


class PaletteEncoding:
    """Term encoding of colours, tag, tickets, palette, and m-copy page."""

    def __init__(self, name, arity, colors, tag):
        require(arity >= 2, f"branching arity must be >= 2, got {arity}")
        self.name = name
        self.arity = arity
        self.atom = F("a")
        self.colors = tuple(colors)
        self.tag = tag
        self.tickets = tuple(
            self.pin(self.colors[i], self.colors[j]) for i, j in ARCS
        )
        self.palette = self.seq(self.tickets)

    def pair(self, s, t):
        pad = (self.atom,) * (self.arity - 2)
        return F("f", s, t, *pad)

    def pin(self, s, t):
        return self.pair(self.tag, self.pair(s, t))

    def seq(self, items):
        tail = self.atom
        for item in reversed(items):
            tail = self.pair(item, tail)
        return tail

    def page(self, m):
        return self.seq([self.palette] * m)


def make_lean_encoding(arity=2):
    """Exact match to JCA.Colouring.Base.Kit and Palette (c2 = f(a, c1), tag = f(c1, a))."""
    a = F("a")
    pad = (a,) * (arity - 2)
    pair = lambda s, t: F("f", s, t, *pad)
    c0 = a
    c1 = pair(a, a)
    c2 = pair(a, c1)
    tag = pair(c1, a)
    return PaletteEncoding(f"lean-d{arity}", arity, (c0, c1, c2), tag)


def make_round22_encoding():
    """Historical Round 22/27 palette (c2 = f(f(a,a), a), marker = f^6(a, a))."""
    a = F("a")
    pair = lambda s, t: F("f", s, t)
    c0 = a
    c1 = pair(a, a)
    c2 = pair(c1, a)
    marker = a
    for _ in range(6):
        marker = pair(marker, a)
    return PaletteEncoding("round22-d2", 2, (c0, c1, c2), marker)


def build_instance(n, edges, enc, *, prefix="outputs", page_override=None):
    """Construct the exact Round 27 / JCA.Colouring.Pins equational instance."""
    m = len(edges)
    for u, v in edges:
        require(0 <= u < n and 0 <= v < n, f"edge {(u, v)} out of range for n={n}")
    if prefix == "outputs":
        # JCA.Colouring.Pins: ∀ h_0..h_{m-1} ∃ y, z, x_0..x_{n-1}
        data = []
        moves = (
            [("all", f"h{e}") for e in range(m)]
            + [("some", "y"), ("some", "z")]
            + [("some", f"x{v}") for v in range(n)]
        )
    elif prefix == "data":
        # Round 27 primary / JCA.Colouring.PinsData: ∃ x_0..x_{n-1} ∀ h_0..h_{m-1} ∃ y, z
        data = [f"x{v}" for v in range(n)]
        moves = [("all", f"h{e}") for e in range(m)] + [("some", "y"), ("some", "z")]
    else:
        raise ValueError(f"unknown prefix mode: {prefix!r}")
    premise = [(V("y"), V("z"))]
    ground_pin = enc.page(m) if page_override is None else page_override
    conclusion = [(V("y"), ground_pin)] + [
        (V(f"h{e}"), enc.pin(V(f"x{u}"), V(f"x{v}"))) for e, (u, v) in enumerate(edges)
    ]
    return data, moves, premise, conclusion


def verify_strategy(data, moves, premise, conclusion, strategy):
    """Independent unify-based verifier for scope, consistency, and relevance."""
    scopes = {
        w: [h for q, h in moves[:i] if q == "all"]
        for i, (q, w) in enumerate(moves)
        if q == "some"
    }
    expected_keys = set(data) | set(scopes)
    if set(strategy) != expected_keys:
        return False, f"strategy keys {sorted(strategy)} != {sorted(expected_keys)}"
    for d in data:
        if vars_in(strategy[d]):
            return False, f"datum {d!r} is not ground: {strategy[d]!r}"
    for w, visible in scopes.items():
        if not vars_in(strategy[w]) <= set(visible):
            return False, f"output {w!r} escapes scope {visible!r}: {strategy[w]!r}"
    active = unify(map_eqs(premise, strategy))
    if active is None:
        return False, "premise is inconsistent under strategy"
    for l, r in map_eqs(conclusion, strategy):
        if apply(l, active) != apply(r, active):
            return False, f"conclusion equation failed relevance: {l!r} != {r!r}"
    return True, active


def is_strict_prefix(p, q):
    return len(p) < len(q) and q[: len(p)] == p


def has_constructor_conclusion(h_name, conclusion):
    hv = V(h_name)
    for l, r in conclusion:
        if l == hv and not is_var(r):
            return True
        if r == hv and not is_var(l):
            return True
    return False


def solve_ground_pins(data, moves, premise, conclusion, base=("a",)):
    """Graph-agnostic exact solver for ground-pinned single-output-equality instances.

    Fail-closed: raises ValueError outside the proved antichain + constructor-headed
    conclusion domain.
    """
    inputs = [h for q, h in moves if q == "all"]
    scopes = {
        w: [h for q, h in moves[:i] if q == "all"]
        for i, (q, w) in enumerate(moves)
        if q == "some"
    }
    if len(premise) != 1:
        raise ValueError("solve_ground_pins requires a single premise equation y = z")
    lhs, rhs = premise[0]
    if not (is_var(lhs) and is_var(rhs)):
        raise ValueError("premise must equate two bare output variables")
    y_name, z_name = lhs[1], rhs[1]
    if y_name == z_name or y_name not in scopes or z_name not in scopes:
        raise ValueError("premise must compare two distinct existential outputs")
    if scopes[y_name] != inputs or scopes[z_name] != inputs:
        raise ValueError("both premise outputs must follow all universal inputs")

    # Confirm the premise alone leaves y, z ungrounded.
    mu_pre = unify(premise)
    require(mu_pre is not None, "y = z must be unifiable on its own")
    require(
        bool(vars_in(apply(V(y_name), mu_pre))) and bool(vars_in(apply(V(z_name), mu_pre))),
        "premise alone unexpectedly grounded y or z",
    )

    joint = unify(premise + conclusion)
    stats = {"states": 0, "unify_checks": 0, "candidate_sites": 0, "distinct_values": 0}
    if joint is None:
        return None, stats

    gy = apply(V(y_name), joint)
    gz = apply(V(z_name), joint)
    if gy != gz or vars_in(gy):
        raise ValueError("joint unifier must ground both premise outputs to one ground tree")

    remaining = [(q, x) for q, x in moves if x not in (y_name, z_name)]
    if not inputs:
        selected = {y_name: gy, z_name: gz}
        sol = inp.solve(
            data,
            remaining,
            map_eqs(premise, selected),
            map_eqs(conclusion, selected),
            base,
        )
        if sol is None:
            return None, stats
        result = {**sol, **selected}
        ok, detail = verify_strategy(data, moves, premise, conclusion, result)
        require(ok, f"internal verification failure on m=0: {detail}")
        return result, stats

    for h in inputs:
        if not has_constructor_conclusion(h, conclusion):
            raise ValueError(f"input {h!r} lacks a constructor-headed conclusion equation")

    all_sites = list(pins.sites(gy))
    site_map = dict(all_sites)
    cand_paths = {}
    for h in inputs:
        h_shape = apply(V(h), joint)
        cand_paths[h] = [
            path for path, sub in all_sites if unify([(sub, h_shape)]) is not None
        ]
    union_paths = sorted(set().union(*cand_paths.values()))
    stats["candidate_sites"] = len(union_paths)

    for i, p in enumerate(union_paths):
        for q in union_paths[i + 1 :]:
            if is_strict_prefix(p, q) or is_strict_prefix(q, p):
                raise ValueError(
                    f"candidate sites do not form an antichain: {p!r} vs {q!r}"
                )

    positions_by_val = defaultdict(list)
    for p in union_paths:
        positions_by_val[site_map[p]].append(p)
    stats["distinct_values"] = len(positions_by_val)

    values_for = {}
    for h in inputs:
        seen = []
        for p in cand_paths[h]:
            val = site_map[p]
            if val not in seen:
                seen.append(val)
        values_for[h] = seen

    rem = {val: len(paths) for val, paths in positions_by_val.items()}
    chosen = {}

    def search(idx, eqs):
        stats["states"] += 1
        if idx == len(inputs):
            used_count = defaultdict(int)
            repl = {}
            for h in inputs:
                val = chosen[h]
                pos = positions_by_val[val][used_count[val]]
                used_count[val] += 1
                repl[pos] = h
            by = pins.replace_sites(gy, repl)
            bz = gy
            selected = {y_name: by, z_name: bz}
            sol = inp.solve(
                data,
                remaining,
                map_eqs(premise, selected),
                map_eqs(conclusion, selected),
                base,
            )
            if sol is None:
                return None
            result = {**sol, **selected}
            ok, detail = verify_strategy(data, moves, premise, conclusion, result)
            require(ok, f"solver reconstructed invalid strategy: {detail}")
            return result

        h = inputs[idx]
        for val in values_for[h]:
            if rem[val] == 0:
                continue
            stats["unify_checks"] += 1
            next_eqs = [*eqs, (V(h), val)]
            if unify(next_eqs) is None:
                continue
            rem[val] -= 1
            chosen[h] = val
            found = search(idx + 1, next_eqs)
            if found is not None:
                return found
            del chosen[h]
            rem[val] += 1
        return None

    return search(0, list(premise) + list(conclusion)), stats


def solve_direct_m1_pairs(data, moves, premise, conclusion, base=("a",)):
    """Unrestricted (B_y, B_z) enumeration over joint-unifiable positions for m = 1.

    Used to cross-check solve_ground_pins without the antichain/multiplicity shortcut.
    """
    inputs = [h for q, h in moves if q == "all"]
    require(len(inputs) == 1, "direct m=1 pair enumeration expects exactly one input")
    h_name = inputs[0]
    y_name, z_name = premise[0][0][1], premise[0][1][1]
    joint = unify(premise + conclusion)
    if joint is None:
        return None, 0, 0
    gy = apply(V(y_name), joint)
    h_shape = apply(V(h_name), joint)
    cand = [path for path, sub in pins.sites(gy) if unify([(sub, h_shape)]) is not None]
    remaining = [(q, x) for q, x in moves if x not in (y_name, z_name)]
    candidate_bodies = []
    for bits in product((False, True), repeat=len(cand)):
        repl = {p: h_name for p, take in zip(cand, bits) if take}
        candidate_bodies.append(pins.replace_sites(gy, repl))
    checked = 0
    for by in candidate_bodies:
        for bz in candidate_bodies:
            checked += 1
            selected = {y_name: by, z_name: bz}
            sol = inp.solve(
                data,
                remaining,
                map_eqs(premise, selected),
                map_eqs(conclusion, selected),
                base,
            )
            if sol is not None:
                result = {**sol, **selected}
                ok, detail = verify_strategy(data, moves, premise, conclusion, result)
                require(ok, f"direct enumeration produced invalid strategy: {detail}")
                return result, checked, len(cand)
    return None, checked, len(cand)


def oracle_3colourable(n, edges):
    """Independent brute-force 3-colouring oracle (no term or ticket logic)."""
    checked = 0
    for colouring in product(range(3), repeat=n):
        checked += 1
        if all(colouring[u] != colouring[v] for u, v in edges):
            return colouring, checked
    return None, checked


def decode_colouring(n, edges, enc, strategy, active):
    """Evaluate x_0..x_{n-1} at the active witness and verify a proper 3-colouring."""
    color_index = {term: idx for idx, term in enumerate(enc.colors)}
    decoded = []
    for v in range(n):
        val = apply(strategy[f"x{v}"], active)
        if val in color_index:
            decoded.append(color_index[val])
        else:
            # Isolated vertices may take any ground term; default to 0 if unincident.
            incident = any(u == v or w == v for u, w in edges)
            require(not incident, f"incident vertex x{v} decoded to non-colour {val!r}")
            decoded.append(0)
    for u, v in edges:
        require(
            decoded[u] != decoded[v],
            f"decoded colouring {decoded} violates edge {(u, v)}",
        )
    return tuple(decoded)


def check_structural_fixtures():
    """Pin Lean's colours, tag, tickets, palette, and Size.lean counts literally."""
    a = F("a")
    f2 = lambda s, t: F("f", s, t)
    lean2 = make_lean_encoding(2)
    r22 = make_round22_encoding()

    # Exact Lean binary and ternary literal fixtures (independent of ARCS).
    require(lean2.colors == (a, f2(a, a), f2(a, f2(a, a))), "Lean colour mismatch")
    require(lean2.tag == f2(f2(a, a), a), "Lean tag mismatch")
    require(r22.colors[2] == lean2.tag, "Round 22 c2 must equal Lean tag")
    require(r22.tag != lean2.tag, "Round 22 marker differs from Lean tag")

    for d in (2, 3):
        enc = make_lean_encoding(d)
        pad = (a,) * (d - 2)
        p = lambda s, t: F("f", s, t, *pad)
        lc0 = a
        lc1 = p(a, a)
        lc2 = p(a, lc1)
        ltag = p(lc1, a)
        lpin = lambda s, t: p(ltag, p(s, t))
        expected_ordered_tickets = (
            lpin(lc0, lc1),
            lpin(lc0, lc2),
            lpin(lc1, lc0),
            lpin(lc1, lc2),
            lpin(lc2, lc0),
            lpin(lc2, lc1),
        )
        require(
            enc.tickets == expected_ordered_tickets,
            f"ordered ticket fixture mismatch for d={d}",
        )
        expected_palette = a
        for tk in reversed(expected_ordered_tickets):
            expected_palette = p(tk, expected_palette)
        require(
            enc.palette == expected_palette,
            f"ordered palette fixture mismatch for d={d}",
        )
        require(
            node_count(enc.palette) == 1 + 42 * d,
            f"palette_size mismatch for d={d}: {node_count(enc.palette)}",
        )
        for m in (0, 1, 2, 6):
            pg = enc.page(m)
            require(
                node_count(pg) == 1 + 43 * d * m,
                f"page_size mismatch for d={d}, m={m}: {node_count(pg)}",
            )
            # Extract all tagged subterms from the actual page.
            extracted = {
                (s[2][1], s[2][2])
                for s in subterms(pg)
                if not is_var(s)
                and s[0] == "f"
                and s[1] == enc.tag
                and not is_var(s[2])
                and s[2][0] == "f"
            }
            expected = set() if m == 0 else {(enc.colors[i], enc.colors[j]) for i, j in ARCS}
            require(extracted == expected, f"extracted table mismatch for d={d}, m={m}")

        # Check exact prefix structure (independent literal fixtures for both variants)
        # and total written instance size against Pins.size_exact / PinsData.size_exact.
        d_out, m_out, p_out, c_out = build_instance(2, [(0, 1)], enc, prefix="outputs")
        require(d_out == [], f"outputs prefix must have empty data, got {d_out!r}")
        require(
            m_out == [("all", "h0"), ("some", "y"), ("some", "z"), ("some", "x0"), ("some", "x1")],
            f"outputs prefix moves mismatch: {m_out!r}",
        )
        require(p_out == [(V("y"), V("z"))], f"outputs premise mismatch: {p_out!r}")
        require(len(c_out) == 2, f"outputs conclusion length mismatch: {len(c_out)}")

        d_dat, m_dat, p_dat, c_dat = build_instance(2, [(0, 1)], enc, prefix="data")
        require(d_dat == ["x0", "x1"], f"data prefix data mismatch: {d_dat!r}")
        require(
            m_dat == [("all", "h0"), ("some", "y"), ("some", "z")],
            f"data prefix moves mismatch: {m_dat!r}",
        )
        require(p_dat == p_out and c_dat == c_out, "data and outputs variants must share D and C")

        edges = [(0, 1), (1, 2), (2, 0)]
        for pref in ("outputs", "data"):
            data, moves, prem, conc = build_instance(3, edges, enc, prefix=pref)
            total = written_size(len(data) + len(moves), prem, conc)
            expected_total = 3 + 8 + len(edges) * (4 + 47 * d)
            require(
                total == expected_total,
                f"size_exact mismatch for d={d}, prefix={pref}: {total} != {expected_total}",
            )

    # Also verify Round 22's palette table invariant and node count.
    require(node_count(r22.palette) == 133, f"Round 22 palette nodes: {node_count(r22.palette)}")
    extracted_r22 = {
        (s[2][1], s[2][2])
        for s in subterms(r22.page(2))
        if not is_var(s)
        and s[0] == "f"
        and s[1] == r22.tag
        and not is_var(s[2])
        and s[2][0] == "f"
    }
    require(
        extracted_r22 == {(r22.colors[i], r22.colors[j]) for i, j in ARCS},
        "Round 22 extracted table mismatch",
    )


def graph_matrix():
    """76 finite graphs: 64 four-vertex simple graphs + 12 targeted structural graphs."""
    graphs = []
    # All 64 labelled simple graphs on 4 vertices (K4 is the unique non-colourable one).
    k4_edges = list(combinations(range(4), 2))
    for idx, bits in enumerate(product((False, True), repeat=len(k4_edges))):
        sel = [e for e, take in zip(k4_edges, bits) if take]
        label = "K4 (Controls.clique)" if all(bits) else f"4v-{idx:02d}"
        graphs.append((label, 4, sel))
    # Targeted graphs covering Controls.triangle, m=0, isolated vertices, loop, repeated/reversed edges, C5, K4+edge.
    graphs.extend(
        [
            ("Controls.triangle (6 directed arcs)", 3, list(ARCS)),
            ("empty (n=0, m=0)", 0, []),
            ("edgeless (n=1, m=0)", 1, []),
            ("edgeless (n=3, m=0)", 3, []),
            ("triangle + isolated vertex", 4, [(0, 1), (1, 2), (2, 0)]),
            ("loop (1v, [(0,0)])", 1, [(0, 0)]),
            ("edge + loop", 2, [(0, 1), (1, 1)]),
            ("K2 single edge", 2, [(0, 1)]),
            ("repEdge ([(0,1),(0,1)])", 2, [(0, 1), (0, 1)]),
            ("reversed repeated edge ([(0,1),(1,0)])", 2, [(0, 1), (1, 0)]),
            ("C5 odd cycle", 5, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)]),
            (
                "K4 + pendant edge",
                5,
                [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (3, 4)],
            ),
        ]
    )
    return graphs


def run_suite_for_encoding(enc, graphs):
    """Compare solve_ground_pins against the independent oracle on both prefixes."""
    summary = {}
    for pref in ("outputs", "data"):
        pos, neg = 0, 0
        details = {}
        for label, n, edges in graphs:
            data, moves, prem, conc = build_instance(n, edges, enc, prefix=pref)
            require(len(prem) == 1 and prem[0] == (V("y"), V("z")), "premise must be y = z")
            require(len(conc) == len(edges) + 1, "conclusion count must be m + 1")

            oracle_col, oracle_checks = oracle_3colourable(n, edges)
            strategy, stats = solve_ground_pins(data, moves, prem, conc)
            expected_sat = oracle_col is not None
            actual_sat = strategy is not None
            require(
                actual_sat == expected_sat,
                f"verdict mismatch on {label} ({enc.name}, {pref}): solver={actual_sat} oracle={expected_sat}",
            )
            if actual_sat:
                pos += 1
                ok, active = verify_strategy(data, moves, prem, conc, strategy)
                require(ok, f"strategy failed verification on {label}: {active}")
                decoded = decode_colouring(n, edges, enc, strategy, active)
                details[label] = (True, strategy, active, decoded, stats, oracle_checks)
            else:
                neg += 1
                details[label] = (False, None, None, None, stats, oracle_checks)
        summary[pref] = (pos, neg, details)
    return summary


def check_direct_m1_crosscheck(enc):
    """Cross-check solve_ground_pins against unrestricted pair enumeration at m = 1."""
    k2_data, k2_moves, k2_prem, k2_conc = build_instance(2, [(0, 1)], enc, prefix="outputs")
    k2_sol, k2_pairs, k2_sites = solve_direct_m1_pairs(k2_data, k2_moves, k2_prem, k2_conc)
    require(k2_sol is not None and k2_sites == 6, f"K2 direct m=1: {k2_sol is not None}, sites={k2_sites}")

    loop_data, loop_moves, loop_prem, loop_conc = build_instance(
        1, [(0, 0)], enc, prefix="outputs"
    )
    loop_sol, loop_pairs, loop_sites = solve_direct_m1_pairs(
        loop_data, loop_moves, loop_prem, loop_conc
    )
    require(
        loop_sol is None and loop_pairs == 1 and loop_sites == 0,
        f"loop direct enumeration: {loop_sol}, pairs={loop_pairs}, sites={loop_sites}",
    )
    return k2_pairs, k2_sites, loop_pairs


def check_controls(enc):
    """Run all misplaced-pin, Round 22, untagged, and fail-closed controls."""
    # Control A: Round 22 solver refuses y = z because premise does not ground y, z.
    d_k2, m_k2, p_k2, c_k2 = build_instance(2, [(0, 1)], enc, prefix="outputs")
    try:
        pins.solve(d_k2, m_k2, p_k2, c_k2)
    except ValueError as exc:
        require("premise does not ground asymmetric output" in str(exc), str(exc))
    else:
        raise AssertionError("Round 22 pins.solve unexpectedly accepted premise y = z")

    # Control B: Historical Round 27 minimal misplaced pin (y = a).
    a = F("a")
    h, k, y, z = map(V, ("h", "k", "y", "z"))
    min_moves = [("all", "h"), ("all", "k"), ("some", "y"), ("some", "z")]
    require(
        r27.solve([], min_moves, [(y, z)], [(y, a), (h, a), (k, a)]) is None,
        "minimal conclusion pin must be rejected",
    )
    moved_min = r27.solve([], min_moves, [(y, z), (y, a)], [(h, a), (k, a)])
    require(moved_min is not None, "minimal premise pin must be accepted")
    ok_min, _ = verify_strategy([], min_moves, [(y, z), (y, a)], [(h, a), (k, a)], moved_min)
    require(ok_min, "minimal premise pin strategy failed verifier")

    # Control C: Identical marked bodies on Controls.triangle (strategy-level misplaced pin).
    tri_edges = list(ARCS)
    d_tri, m_tri, p_tri, c_tri = build_instance(3, tri_edges, enc, prefix="outputs")
    tri_strat, _ = solve_ground_pins(d_tri, m_tri, p_tri, c_tri)
    require(tri_strat is not None, "Controls.triangle must have a strategy")
    dup_strat = {**tri_strat, "z": tri_strat["y"]}
    ok_orig, reason_orig = verify_strategy(d_tri, m_tri, p_tri, c_tri, dup_strat)
    require(not ok_orig and "failed relevance" in reason_orig, f"expected relevance failure, got {ok_orig}, {reason_orig}")
    # Moving y = G_6 into the premise admits the identical-body strategy.
    p_tri_moved = [*p_tri, c_tri[0]]
    c_tri_moved = c_tri[1:]
    ok_moved, _ = verify_strategy(d_tri, m_tri, p_tri_moved, c_tri_moved, dup_strat)
    require(ok_moved, "identical-body strategy must pass when y = G_6 moves to premise")

    # Control D: Graph-level verdict flip on repEdge with single-copy palette P.
    rep_edges = [(0, 1), (0, 1)]
    d_rep1, m_rep1, p_rep1, c_rep1 = build_instance(
        2, rep_edges, enc, prefix="outputs", page_override=enc.palette
    )
    rep1_sol, rep1_stats = solve_ground_pins(d_rep1, m_rep1, p_rep1, c_rep1)
    require(rep1_sol is None, "single-copy palette on repEdge with conclusion pin must fail")
    # Moving y = P into the premise makes the exact same single-copy instance solvable.
    by_slot0 = pins.prior.insert(enc.palette, enc.tickets[0], V("h0"))
    bz_slot0 = pins.prior.insert(enc.palette, enc.tickets[0], V("h1"))
    require(by_slot0 is not None and bz_slot0 is not None, "slot 0 insertion failed")
    rep1_moved_strat = {
        "y": by_slot0,
        "z": bz_slot0,
        "x0": enc.colors[0],
        "x1": enc.colors[1],
    }
    ok_rep1_moved, _ = verify_strategy(
        d_rep1, m_rep1, [*p_rep1, c_rep1[0]], c_rep1[1:], rep1_moved_strat
    )
    require(ok_rep1_moved, "single-copy palette on repEdge with premise pin must pass")
    # Restoring 2 copies of the palette (G_2 = page(2)) restores acceptance under y = z.
    d_rep2, m_rep2, p_rep2, c_rep2 = build_instance(2, rep_edges, enc, prefix="outputs")
    rep2_sol, _ = solve_ground_pins(d_rep2, m_rep2, p_rep2, c_rep2)
    require(rep2_sol is not None, "two-copy palette on repEdge must pass")

    # Control E: Moving edge equations into the premise accepts loop and K4.
    for label, n, edges in [
        ("loop", 1, [(0, 0)]),
        ("K4", 4, list(combinations(range(4), 2))),
    ]:
        d_g, m_g, p_g, c_g = build_instance(n, edges, enc, prefix="outputs")
        p_edge_moved = [*p_g, *c_g[1:]]
        c_edge_moved = [c_g[0]]
        triv = {"y": enc.page(len(edges)), "z": enc.page(len(edges))}
        for v in range(n):
            triv[f"x{v}"] = enc.atom
        ok_em, detail_em = verify_strategy(d_g, m_g, p_edge_moved, c_edge_moved, triv)
        require(ok_em, f"edge-in-premise false positive failed on {label}: {detail_em}")

    # Control F: Untagged palette accepts loop and K4 (mirroring JCA.Colouring.Pins.Untagged),
    # and solve_ground_pins fails closed with ValueError (non-antichain candidate sites).
    raw_tickets = [enc.pair(enc.colors[i], enc.colors[j]) for i, j in ARCS]
    raw_palette = enc.seq(raw_tickets)
    for label, n, edges in [
        ("loop", 1, [(0, 0)]),
        ("K4", 4, list(combinations(range(4), 2))),
    ]:
        m = len(edges)
        raw_page = enc.seq([raw_palette] * m)
        moves_u = (
            [("all", f"h{e}") for e in range(m)]
            + [("some", "y"), ("some", "z")]
            + [("some", f"x{v}") for v in range(n)]
        )
        prem_u = [(V("y"), V("z"))]
        conc_u = [(V("y"), raw_page)] + [
            (V(f"h{e}"), enc.pair(V(f"x{u}"), V(f"x{v}"))) for e, (u, v) in enumerate(edges)
        ]
        # Replace c1 = f(a, a) inside raw_tickets[0] = f(a, f(a, a)) by h_e.
        blocks = []
        for e in range(m):
            marked_first = enc.pair(enc.atom, V(f"h{e}"))
            blocks.append(enc.seq([marked_first, *raw_tickets[1:]]))
        untagged_strat = {"y": enc.seq(blocks), "z": raw_page}
        for v in range(n):
            untagged_strat[f"x{v}"] = enc.atom
        ok_u, det_u = verify_strategy([], moves_u, prem_u, conc_u, untagged_strat)
        require(ok_u, f"untagged false positive failed on {label}: {det_u}")
        if label == "loop":
            # For loop, f(x0, x0) matches only disjoint f(a, a) occurrences (an antichain),
            # so solve_ground_pins itself discovers the false positive.
            found_u, _ = solve_ground_pins([], moves_u, prem_u, conc_u)
            require(found_u is not None, "solve_ground_pins should discover untagged loop false positive")
        else:
            # For K4, f(x_u, x_v) with u != v matches nested f-nodes, so solve_ground_pins fails closed.
            try:
                solve_ground_pins([], moves_u, prem_u, conc_u)
            except ValueError as exc:
                require("antichain" in str(exc), f"unexpected error on untagged {label}: {exc}")
            else:
                raise AssertionError(f"solve_ground_pins did not fail closed on untagged {label}")

    # Control G: Unconstrained input fails closed with ValueError.
    try:
        solve_ground_pins([], [("all", "h0"), ("some", "y"), ("some", "z")], [(V("y"), V("z"))], [(V("y"), enc.atom)])
    except ValueError as exc:
        require("constructor-headed" in str(exc), str(exc))
    else:
        raise AssertionError("solve_ground_pins did not refuse unconstrained input")

    return rep1_stats


def check():
    check_structural_fixtures()
    graphs = graph_matrix()
    lean2 = make_lean_encoding(2)
    r22 = make_round22_encoding()
    lean3 = make_lean_encoding(3)

    # Full 75-graph comparison on Lean binary palette and Round 22 binary palette.
    lean2_res = run_suite_for_encoding(lean2, graphs)
    r22_res = run_suite_for_encoding(r22, graphs)

    # Ternary padded smoke suite (matching Controls.ternary, arity d = 3).
    ternary_labels = {
        "K4 (Controls.clique)",
        "Controls.triangle (6 directed arcs)",
        "empty (n=0, m=0)",
        "loop (1v, [(0,0)])",
        "K2 single edge",
        "repEdge ([(0,1),(0,1)])",
        "C5 odd cycle",
        "K4 + pendant edge",
    }
    ternary_graphs = [g for g in graphs if g[0] in ternary_labels]
    lean3_res = run_suite_for_encoding(lean3, ternary_graphs)

    # Direct m = 1 unrestricted pair enumeration cross-check.
    k2_pairs, k2_sites, loop_pairs = check_direct_m1_crosscheck(lean2)

    # All misplaced-pin, Round 22, untagged, and fail-closed controls.
    rep1_stats = check_controls(lean2)

    # Extract featured witness and negative justifications for reporting.
    _, _, out_details = lean2_res["outputs"]
    _, tri_strat, tri_active, tri_col, tri_stats, _ = out_details[
        "Controls.triangle (6 directed arcs)"
    ]
    ticket_idx = {t: i for i, t in enumerate(lean2.tickets)}
    tri_tickets = [ticket_idx[apply(V(f"h{e}"), tri_active)] for e in range(6)]
    require(tri_col == (0, 1, 2), f"unexpected triangle witness colouring: {tri_col}")
    require(tri_tickets == [0, 1, 2, 3, 4, 5], f"unexpected triangle tickets: {tri_tickets}")
    # Also verify the exact Lean Pins.body witness (one marked ticket per palette block).
    tri_d, tri_m, tri_p, tri_c = build_instance(3, list(ARCS), lean2, prefix="outputs")
    lean_tri_blocks = [
        pins.prior.insert(lean2.palette, lean2.tickets[e], V(f"h{e}")) for e in range(6)
    ]
    require(all(b is not None for b in lean_tri_blocks), "Lean triangle block insertion failed")
    lean_tri_strat = {
        "y": lean2.seq(lean_tri_blocks),
        "z": lean2.page(6),
        "x0": lean2.colors[0],
        "x1": lean2.colors[1],
        "x2": lean2.colors[2],
    }
    ok_lt, lt_active = verify_strategy(tri_d, tri_m, tri_p, tri_c, lean_tri_strat)
    require(ok_lt, f"Lean Pins.body triangle witness failed verification: {lt_active}")
    lt_tickets = [ticket_idx[apply(V(f"h{e}"), lt_active)] for e in range(6)]
    require(lt_tickets == [0, 1, 2, 3, 4, 5], f"Lean triangle tickets mismatch: {lt_tickets}")
    require(
        lean_tri_strat["y"] != tri_strat["y"],
        "solve_ground_pins packs distinct tickets into block 0, unlike Pins.body",
    )

    _, _, _, _, loop_stats, loop_oracle_checks = out_details["loop (1v, [(0,0)])"]
    _, _, _, _, k4_stats, k4_oracle_checks = out_details["K4 (Controls.clique)"]
    require(k4_oracle_checks == 81, f"expected 81 oracle checks on K4, got {k4_oracle_checks}")

    for pref in ("outputs", "data"):
        pos2, neg2, _ = lean2_res[pref]
        pos_r22, neg_r22, _ = r22_res[pref]
        pos3, neg3, _ = lean3_res[pref]
        require((pos2, neg2) == (72, 4), f"unexpected Lean-d2 counts ({pref}): {(pos2, neg2)}")
        require((pos_r22, neg_r22) == (72, 4), f"unexpected Round22 counts ({pref}): {(pos_r22, neg_r22)}")
        require((pos3, neg3) == (5, 3), f"unexpected Lean-d3 counts ({pref}): {(pos3, neg3)}")

    print(
        "Structural fixtures passed: Lean d=2 (palette=85, page(m)=1+86m), "
        "Lean d=3 (palette=127, page(m)=1+129m), Round 22 d=2 (palette=133, c2=Lean.tag)."
    )
    print(
        "Oracle comparisons passed: 76 graphs x 2 prefixes (72 colourable, 4 non-colourable) "
        "on Lean-d2 and Round22-d2; 8 graphs x 2 prefixes (5 colourable, 3 non-colourable) on Lean-d3."
    )
    print(
        f"Direct m=1 pair cross-check passed: K2 found first witness on pair {k2_pairs} tried "
        f"(out of {4 ** k2_sites} possible pairs, {k2_sites} unifiable sites); "
        f"loop exhausted {loop_pairs}/1 pair (0 unifiable sites)."
    )
    print(
        f"Featured witness (Controls.triangle, outputs): colours={tri_col}, "
        f"active tickets={tri_tickets}, search states={tri_stats['states']}."
    )
    print(
        f"Justified negatives (outputs): loop (sites={loop_stats['candidate_sites']}, "
        f"states={loop_stats['states']}, oracle={loop_oracle_checks}/3); "
        f"K4 (sites={k4_stats['candidate_sites']}, states={k4_stats['states']}, "
        f"unify_checks={k4_stats['unify_checks']}, oracle={k4_oracle_checks}/81)."
    )
    print(
        f"Controls passed: Round 22 pins.solve refusal, minimal y=a misplaced pin, "
        f"identical-body triangle misplaced pin, single-copy palette repEdge verdict flip "
        f"(states={rep1_stats['states']}), edge-in-premise false positives, "
        f"untagged false positives + fail-closed antichain refusal, and unconstrained-input refusal."
    )


if __name__ == "__main__":
    check()
