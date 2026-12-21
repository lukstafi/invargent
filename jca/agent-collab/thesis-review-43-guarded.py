"""Isolate review 43's guarded non-inductive package and its inductive controls."""
if not __debug__:
    raise RuntimeError(
        "thesis-review-43-guarded.py requires __debug__ (do not run with -O / PYTHONOPTIMIZE)"
    )

import replay_support
replay_support.guard(__name__, __file__, revision="3afa055", compiler="--compiler")

import argparse
import json
import os
from pathlib import Path
import re
import runpy
import signal
import subprocess
from tempfile import TemporaryDirectory

import z3

HERE = Path(__file__).resolve().parent
REPO = HERE.parent.parent
REV43 = runpy.run_path(str(HERE / "thesis-review-43.py"))
legal = REV43["legal"]
admits = REV43["admits"]
cap = REV43["cap"]
prove = REV43["prove"]


def replace_once(text, old, new):
    count = text.count(old)
    assert count == 1, f"expected 1 occurrence of {old!r}, got {count}"
    return text.replace(old, new, 1)


def pkg_b(k, r):
    return z3.And(0 <= r, cap(k, r))


def pkg_b_neg1(k, r):
    return z3.And(-1 <= r, cap(k, r))


def pkg_stage1(k, r):
    return z3.And(-1 <= r, cap(k, r), z3.Or(k - r <= 1, k == 1))


def admits_tri(x, k):
    return z3.And(legal(k), x + k <= 1)


def admits_single(x, k):
    return k == x


def verify_symbolic():
    """Verify admission, guard exclusion, witness keys, and induction counterexamples in Z3."""
    i_int, r_int = z3.Ints("i_int r_int")
    i = z3.ToReal(i_int)
    r = z3.ToReal(r_int)
    k, t = z3.Reals("k t")

    int_domain = z3.And(0 <= i_int, i_int <= 1)

    def opens(adm, pkg, inp, res):
        return z3.ForAll(k, z3.Implies(adm(inp, k), pkg(k, res)))

    def check_base(adm, pkg):
        prove(z3.Implies(z3.And(int_domain, adm(i, k)), pkg(k, i)))

    def check_guard_excluded(adm, pkg):
        prove(z3.Implies(z3.And(int_domain, opens(adm, pkg, i, r)), z3.Not(i_int + 1 <= r_int)))

    def check_inductive(adm, pkg, succ, *, extra_dom=True):
        prem = z3.And(int_domain, extra_dom, r_int <= i_int, opens(adm, pkg, i, r), adm(i, t))
        prove(z3.Implies(prem, pkg(t, succ)))

    def check_counterexample(adm, pkg, succ_fn, inp_val, res_val):
        inp_r = z3.RealVal(inp_val)
        res_r = z3.RealVal(res_val)
        out_r = z3.RealVal(succ_fn(inp_val, res_val))
        # Input is legal, res_val passes fallthrough (res_val <= inp_val),
        # survives EVERY admitted key of inp_val, and succ fails at some admitted key.
        assert 0 <= inp_val <= 1 and res_val <= inp_val
        prove(opens(adm, pkg, inp_r, res_r))
        prove(z3.Exists(t, z3.And(adm(inp_r, t), z3.Not(pkg(t, out_r)))))

    # 1. Supplied WIfLt conditional key witness:
    #    u(i, k) = (1 - i + k)/2 for k < 1, and (1 - i)/2 for k = 1.
    u = z3.If(k < 1, (1 - i + k) / 2, (1 - i) / 2)
    # Witness key is admitted for every legal (i, k) in A(i, k), including k = 1.
    prove(z3.Implies(z3.And(int_domain, admits(i, k)), admits(i, u)))
    prove(z3.Implies(z3.And(int_domain, admits(i, 1)), admits(i, (1 - i) / 2)))
    # Witness key alone excludes the guard i + 1 <= r under C (hence also under B).
    prove(z3.Implies(z3.And(int_domain, admits(i, k), cap(u, r)), z3.Not(i_int + 1 <= r_int)))
    # Under the fallthrough guard complement r <= i, C is inductive at the witness key.
    prove(z3.Implies(z3.And(int_domain, admits(i, k), r_int <= i_int, cap(u, r)), cap(k, 2 * r - i)))
    # Negative control: without the guard complement (opening only at an arbitrary
    # single admitted key k = 1 for i = 0), r = 1 satisfies C(1, 1) while 2*1 - 0 = 2
    # violates C(1, 2).
    prove(z3.And(admits(0, 1), cap(1, 1), z3.Not(cap(1, 2))))

    # 2. Primary full-admission pair (C vs B = 0 <= r /\ C).
    for pkg in (cap, pkg_b, pkg_b_neg1, pkg_stage1):
        check_base(admits, pkg)
        check_guard_excluded(admits, pkg)

    # Inductive controls under full admission.
    check_inductive(admits, cap, 2 * r - i)
    check_inductive(admits, pkg_b, i)  # successor returns x
    check_inductive(admits, lambda kk, rr: z3.And(rr == i, pkg_b(kk, rr)), 2 * r - i)

    # Non-inductive universal counterexamples (survive every admitted key).
    check_counterexample(admits, pkg_b, lambda x, y: 2 * y - x, 1, 0)
    # B IS inductive when restricted to i = 0 (domain-narrowing sensitivity).
    check_inductive(admits, pkg_b, 2 * r - i, extra_dom=(i_int == 0))

    # B_ge_neg1 fails at BOTH i = 0 and i = 1 (no nonempty subdomain rescues it).
    check_counterexample(admits, pkg_b_neg1, lambda x, y: 2 * y - x, 0, -1)
    check_counterexample(admits, pkg_b_neg1, lambda x, y: 2 * y - x, 1, -1)

    # B_stage1 survives one step from r = 0 at i = 1 (2*0 - 1 = -1 stays in R_1),
    # then escapes from r = -1 to 2*(-1) - 1 = -3.
    prove(z3.Implies(admits(1, t), pkg_stage1(t, -1)))
    check_counterexample(admits, pkg_stage1, lambda x, y: 2 * y - x, 1, -1)
    check_inductive(admits, pkg_stage1, 2 * r - i, extra_dom=(i_int == 0))

    # U_shift (same C, shifted successor 2*r - i + 1): fails at i = 0, r = 0 -> 1
    # (violating k + 1 <= 1 for k in (0, 1)) and at i = 1, r = 1 -> 2 (violating r <= 1).
    check_counterexample(admits, cap, lambda x, y: 2 * y - x + 1, 0, 0)
    check_counterexample(admits, cap, lambda x, y: 2 * y - x + 1, 1, 1)

    # 3. Minimized guard-preserving reproducers (pure triangle and single key).
    c_tri = lambda kk, rr: kk + rr <= 1
    b_tri = lambda kk, rr: z3.And(0 <= rr, kk + rr <= 1)
    for pkg in (c_tri, b_tri):
        check_base(admits_tri, pkg)
        check_guard_excluded(admits_tri, pkg)
    # Witness key u_tri = 1 - i excludes the guard directly.
    prove(z3.Implies(int_domain, admits_tri(i, 1 - i)))
    prove(z3.Implies(z3.And(int_domain, c_tri(1 - i, r)), z3.Not(i_int + 1 <= r_int)))
    check_inductive(admits_tri, c_tri, 2 * r - i)
    check_counterexample(admits_tri, b_tri, lambda x, y: 2 * y - x, 1, 0)

    c_single = lambda kk, rr: rr <= kk
    b_single = lambda kk, rr: z3.And(0 <= rr, rr <= kk)
    for pkg in (c_single, b_single):
        check_base(admits_single, pkg)
        check_guard_excluded(admits_single, pkg)
    prove(z3.Implies(z3.And(int_domain, c_single(i, r)), z3.Not(i_int + 1 <= r_int)))
    check_inductive(admits_single, c_single, 2 * r - i)
    check_counterexample(admits_single, b_single, lambda x, y: 2 * y - x, 1, 0)

    # 4. Corrected reachable-guard neighbor control:
    #    r = 1 /\ (k + r <= 2 \/ k = 1) permits r = 1 at EVERY admitted key of i = 0,
    #    making the guard i + 1 <= r reachable at i = 0, r = 1.
    neighbor_pkg = lambda kk, rr: z3.And(rr == 1, z3.Or(kk + rr <= 2, kk == 1))
    prove(opens(admits, neighbor_pkg, 0, 1))
    # Contrast with the unfixed k+l + -1 typo in thesis-review-43.py (leaves x+l <= 1),
    # which fails to permit r = 1 at k = 1/2:
    unfixed_pkg = lambda kk, rr: z3.And(rr == 1, z3.Or(kk + rr <= 1, kk == 1))
    prove(z3.And(admits(0, z3.Q(1, 2)), z3.Not(unfixed_pkg(z3.Q(1, 2), 1))))

    print(
        "Verified symbolic obligations, WIfLt witness branches, universal counterexamples "
        "(B, B_ge_neg1, B_stage1, U_shift, min_tri_B, min_single_B), inductive controls, "
        "and the corrected reachable-guard neighbor in Z3."
    )


def build_variants():
    base_src = (REPO / "examples/limit_result_keys.gadt").read_text(encoding="utf-8")
    hist_src = (HERE / "limit_result_keys.gadt").read_text(encoding="utf-8")
    no_test = base_src[:base_src.index("test (")]
    one_test = "test (let p = run 1 2 (S Z) in observe p)\n"

    variants = {}
    variants["hist_bool"] = hist_src
    variants["C_ind"] = base_src
    variants["B_ge0"] = replace_once(base_src, "∃l[l≤1", "∃l[0≤l ∧ l≤1")
    variants["B_ge_neg1"] = replace_once(base_src, "∃l[l≤1", "∃l[(-1)≤l ∧ l≤1")
    variants["B_stage1"] = replace_once(
        base_src,
        "∃l[l≤1 ∧ min(x+l + -1,1 + -x)≤0]",
        "∃l[(-1)≤l ∧ l≤1 ∧ min(x+l + -1,1 + -x)≤0 ∧ min(x + -l + -1,1 + -x)≤0]",
    )
    variants["U_shift"] = replace_once(
        replace_once(base_src, "Integer (2 j + -i)", "Integer (2 j + -i + 1)"),
        "2*r-x",
        "2*r-x+1",
    )
    variants["B_ge0_const_succ"] = replace_once(variants["B_ge0"], "r -> next x r", "_ -> x")
    variants["B_ge0_captured"] = replace_once(variants["B_ge0"], "∃l[0≤l", "∃l[l=i ∧ 0≤l")

    neigh = replace_once(no_test, "r -> next x r", "_ -> 1")
    neigh = replace_once(neigh, "| Z -> x", "| Z -> 1")
    neigh = replace_once(neigh, "x+l + -1", "x+l + -2")
    neigh = replace_once(neigh, "∃l[l≤1", "∃l[l=1")
    neigh += "test (let p = run 0 1 (S Z) in observe p)\n"
    variants["neighbor_reachable_assert"] = neigh
    variants["neighbor_reachable_num"] = replace_once(
        neigh, "lo <= r -> assert false", "lo <= r -> r"
    )

    variants["min_full_C"] = no_test + one_test
    variants["min_full_B"] = replace_once(variants["min_full_C"], "∃l[l≤1", "∃l[0≤l ∧ l≤1")

    tri_base = replace_once(
        no_test,
        "0≤i ∧ i≤1 ∧ 0≤x ∧ x≤1 ∧ min(i+x + -1,2 + -i + -x)≤0",
        "0≤i ∧ i≤1 ∧ 0≤x ∧ x≤1 ∧ i+x≤1",
    )
    variants["min_tri_C"] = replace_once(tri_base, "l≤1 ∧ min(x+l + -1,1 + -x)≤0", "x+l≤1") + one_test
    variants["min_tri_B"] = replace_once(tri_base, "l≤1 ∧ min(x+l + -1,1 + -x)≤0", "0≤l ∧ x+l≤1") + one_test

    single_base = replace_once(
        no_test,
        "0≤i ∧ i≤1 ∧ 0≤x ∧ x≤1 ∧ min(i+x + -1,2 + -i + -x)≤0",
        "0≤i ∧ i≤1 ∧ x=i",
    )
    variants["min_single_C"] = replace_once(single_base, "l≤1 ∧ min(x+l + -1,1 + -x)≤0", "l≤x") + one_test
    variants["min_single_B"] = replace_once(single_base, "l≤1 ∧ min(x+l + -1,1 + -x)≤0", "0≤l ∧ l≤x") + one_test

    variants["notest_C"] = no_test
    variants["notest_B"] = replace_once(no_test, "∃l[l≤1", "∃l[0≤l ∧ l≤1")
    return variants


def check_exported_scheme(signature, *, expect_adm, expect_pkg, single_key_alias=False):
    text = " ".join(signature.split()).split("val run : ")[1]
    pattern = (
        r"∀([a-z, ]+)\[(.*?)\]\. Integer (\w+) → Integer \((\w+) \+ 1\) → Nat → "
        r"∃(\w+)\[(.*?)\]\.Integer (\w+)$"
    )
    match = re.fullmatch(pattern, text)
    assert match, text
    names, pre, inp_name, thr_name, pay_name, post, res_name = match.groups()
    public = set(names.split(", "))
    assert thr_name == inp_name and inp_name in public, match.groups()
    assert pay_name == res_name and pay_name not in public, match.groups()
    x = z3.Real(inp_name)
    r = z3.Real(pay_name)
    parse = replay_support.parse_printed_numeric_atoms
    parsed_pre = z3.And(*parse(pre.split(" ∧ "), z3, z3.Real))
    parsed_post = z3.And(*parse(post.split(" ∧ "), z3, z3.Real))
    if single_key_alias and len(public) == 1:
        # When admission equates x = i, the printed signature substitutes x -> i.
        prove(parsed_pre == legal(x))
        prove(parsed_post == expect_pkg(x, x, r))
    else:
        assert len(public) == 2, match.groups()
        (key_name,) = public - {inp_name}
        k = z3.Real(key_name)
        prove(parsed_pre == expect_adm(x, k))
        prove(z3.Implies(legal(k), parsed_post == expect_pkg(x, k, r)))


SUCCESSOR_FAILURES = {
    "B_ge0": 0, "B_ge_neg1": -1, "B_stage1": -1, "U_shift": 1,
    "min_full_B": 0, "min_tri_B": 0, "min_single_B": 0, "notest_B": 0,
}
SUCCESSOR_ERROR = "Contradiction in num: The recursive step violates the written result bound"


def check_successor(name, stdout, stderr):
    assert SUCCESSOR_ERROR in stdout, (name, stdout[-500:])
    assert f"for recursive result {SUCCESSOR_FAILURES[name]}" in stdout, (name, stdout[-500:])
    assert "diagnostic_retry=flexible" not in stderr and "TRACE pass" not in stderr, (name, stderr[-500:])
    assert "exclude_bands" in stderr and "joint_retry" not in stderr, (name, stderr[-500:])


def check_compiler(compiler, *, refute_successors=False):
    """Run bounded end-to-end compiler checks using ordinary invargent CLI flags.

    Uses -check_verbose (no transient file paths) so --save-programs saves
    self-contained .args files while still asserting direct Checker activity.
    """
    variants = build_variants()
    # Honor replay-all's --check-timeout (JCA_CHECK_TIMEOUT_MS) when present,
    # keeping deterministic resource-limit-only checking (0) for direct runs.
    check_timeout_ms = os.environ.get("JCA_CHECK_TIMEOUT_MS") or "0"
    r43_flags = [
        "-iterations_timeout", "4",
        "-num_abduction_timeout", "40",
        "-check_timeout", check_timeout_ms,
        "-check_rlimit", "1000000",
        "-check_verbose",
        "-full_annot",
        "-trace", "-trace_answers", "-reached",
    ]
    def_flags = [
        "-check_timeout", check_timeout_ms,
        "-check_rlimit", "1000000",
        "-check_verbose",
        "-full_annot",
        "-trace", "-trace_answers", "-reached",
    ]

    with TemporaryDirectory() as tmp:
        tmp_path = Path(tmp)

        def compile_case(name, flags, *, base_timeout=90, ml=False):
            path = tmp_path / f"{name}.gadt"
            path.write_text(variants[name], encoding="utf-8")
            extra = ["-overwrite_ml" if ml else "-no_ml"]
            cmd = [str(compiler), *flags, *extra, str(path)]
            timeout = replay_support.compiler_timeout(base_timeout, [*flags, *extra])
            proc = subprocess.run(cmd, text=True, capture_output=True, timeout=timeout)
            return proc, path

        def checker_ran(proc):
            return "Checker obligation:" in proc.stdout or "Checker: run:" in proc.stdout

        # 1. Historical Boolean arm fails at Type_mismatch before induction.
        proc, _ = compile_case("hist_bool", r43_flags)
        assert proc.returncode != 0 and "Type mismatch" in proc.stdout, proc
        assert not checker_ran(proc), "hist_bool unexpectedly invoked Checker"

        # 2. Accepted inductive controls: check scheme, Checker activity, and OCaml execution.
        accepted_specs = [
            ("C_ind", "0\n1\n", lambda x, k: z3.And(legal(x), admits(x, k)),
             lambda x, k, r: cap(k, r)),
            ("B_ge0_const_succ", "0\n1\n", lambda x, k: z3.And(legal(x), admits(x, k)),
             lambda x, k, r: pkg_b(k, r)),
            ("B_ge0_captured", "0\n1\n", lambda x, k: z3.And(legal(x), admits(x, k)),
             lambda x, k, r: z3.And(r == x, pkg_b(k, r))),
            ("min_full_C", "1\n", lambda x, k: z3.And(legal(x), admits(x, k)),
             lambda x, k, r: cap(k, r)),
            ("min_tri_C", "1\n", lambda x, k: z3.And(legal(x), admits_tri(x, k)),
             lambda x, k, r: k + r <= 1),
            ("min_single_C", "1\n", lambda x, k: z3.And(legal(x), admits_single(x, k)),
             lambda x, k, r: r <= k),
            ("neighbor_reachable_num", "1\n", None, None),
        ]
        for name, expected_out, exp_adm, exp_pkg in accepted_specs:
            proc, path = compile_case(name, r43_flags, ml=True)
            assert proc.returncode == 0, (name, proc.stdout[-500:], proc.stderr[-500:])
            if proc.returncode != 0:
                continue
            ml_path = path.with_suffix(".ml")
            gadti_path = path.with_suffix(".gadti")
            assert ml_path.exists() and gadti_path.exists(), (name, ml_path.exists(), gadti_path.exists())
            if not (ml_path.exists() and gadti_path.exists()):
                continue
            # Positive control: accepted runs emit verbose Checker obligations.
            assert checker_ran(proc), (name, "expected verbose Checker output")
            runtime = subprocess.check_output(["ocaml", "-noinit", str(ml_path)], text=True)
            assert runtime == expected_out, (name, runtime, expected_out)
            if exp_adm is not None:
                check_exported_scheme(
                    gadti_path.read_text(encoding="utf-8"),
                    expect_adm=exp_adm,
                    expect_pkg=exp_pkg,
                    single_key_alias=(name == "min_single_C"),
                )

        # 3. Reachable guard fails definitely via call-key admission.
        proc, _ = compile_case("neighbor_reachable_assert", r43_flags)
        assert proc.returncode != 0, proc
        assert "No admitted call key avoids every guarded band" in proc.stdout, proc.stdout
        assert "diagnostic_retry=flexible" not in proc.stderr, proc.stderr
        assert not checker_ran(proc), "neighbor_reachable_assert unexpectedly invoked Checker"

        # Keep the default replay pinned to the historical revision.
        if refute_successors:
            for flags in (r43_flags, def_flags):
                for name in SUCCESSOR_FAILURES:
                    proc, _ = compile_case(name, flags)
                    assert proc.returncode == 2 and not checker_ran(proc), (name, proc)
                    check_successor(name, proc.stdout, proc.stderr)
            proc, _ = compile_case("C_ind", def_flags, base_timeout=60)
            assert proc.returncode == 0 and checker_ran(proc), proc
            print(f"Verified the guarded controls and {len(SUCCESSOR_FAILURES)} successor refusals at both bounds.")
            return

        # 4. Non-inductive guarded packages under review-43 bounds fail in inference
        #    (numerical abduction failed after rigid + diagnostic flexible passes)
        #    with zero Checker calls.
        for name, expect_hints in [
            ("B_ge0", True),
            ("B_ge_neg1", True),
            ("min_full_B", True),
            ("min_tri_B", False),
            ("min_single_B", True),
        ]:
            proc, _ = compile_case(name, r43_flags, base_timeout=90)
            assert proc.returncode != 0, (name, proc.stdout)
            assert "No answer in num: numerical abduction failed" in proc.stdout, (name, proc.stdout)
            assert "TRACE item run diagnostic_retry=flexible" in proc.stderr, (name, proc.stderr[-400:])
            assert not checker_ran(proc), (name, "unexpectedly invoked Checker during inference")
            if expect_hints:
                assert "-num_abduction_timeout" in proc.stdout, (name, proc.stdout)
                assert "-num_abduction_fail" in proc.stdout, (name, proc.stdout)

        # 5. Under default bounds (-num_abduction_timeout 1000), guarded variants with
        #    tests hit Guard_search_limit (-guard_abduction_work 8000000) in the rigid pass
        #    and skip diagnostic_retry=flexible, while C_ind still accepts.
        proc, _ = compile_case("C_ind", def_flags, base_timeout=60)
        assert proc.returncode == 0, ("def C_ind", proc.stdout[-500:], proc.stderr[-400:])
        if proc.returncode == 0:
            assert checker_ran(proc), "def C_ind expected verbose Checker output"
        for name in ("B_ge0", "B_ge_neg1", "min_full_B", "min_tri_B"):
            proc, _ = compile_case(name, def_flags, base_timeout=60)
            assert proc.returncode != 0, (name, proc.stdout)
            assert "guarded numeric abduction exhausted its work limit" in proc.stdout, (name, proc.stdout)
            assert "TRACE num_limit check=guarded_abduction.work" in proc.stderr, (name, proc.stderr[-400:])
            assert "diagnostic_retry=flexible" not in proc.stderr, (name, proc.stderr[-400:])
            assert not checker_ran(proc), (name, "default-bound failure unexpectedly invoked Checker")

    print(
        "Verified review 43 guarded compiler variants (historical Type_mismatch, 7 accepted "
        "inductive/runtime controls, reachable-guard Unavailable_key, 5 review-43-bound "
        "abduction failures, and 4 default-bound guard-work exhaustions)."
    )


def strip_times(line):
    return re.sub(r" t=[0-9]+\.[0-9]+s\b", "", line)


def run_shape_probe(probe_exe, *, timeout_s=90, refute_successors=False):
    """Run the full variant matrix through ShapeProbe.exe and verify phase verdicts."""
    variants = build_variants()
    r43_flags = [
        "-iterations_timeout", "4",
        "-num_abduction_timeout", "40",
        "-check_timeout", "0",
        "-check_rlimit", "1000000",
        "-full_annot", "-no_ml",
    ]
    def_flags = [
        "-check_timeout", "0",
        "-check_rlimit", "1000000",
        "-full_annot", "-no_ml",
    ]
    # Each entry: (regime, name, flags, bound_s, expected_kind, expected_error_sub, expected_trace_sub)
    # expected_kind in {"accepted", "infer_failed", "bounded_stall"}
    plan = [
        ("r43", "hist_bool", r43_flags, timeout_s, "infer_failed", "Type mismatch", None),
        ("r43", "C_ind", r43_flags, timeout_s, "accepted", None, "TRACE guard_work"),
        ("r43", "B_ge0", r43_flags, timeout_s, "infer_failed", "numerical abduction failed", "diagnostic_retry=flexible"),
        ("r43", "B_ge_neg1", r43_flags, timeout_s, "infer_failed", "numerical abduction failed", "diagnostic_retry=flexible"),
        ("r43", "B_stage1", r43_flags, timeout_s, "infer_failed", "numerical abduction failed", "guarded_abduction.work"),
        ("r43", "U_shift", r43_flags, timeout_s, "infer_failed", "numerical abduction failed", "guarded_abduction.work"),
        ("r43", "B_ge0_const_succ", r43_flags, timeout_s, "accepted", None, "TRACE guard_work"),
        ("r43", "B_ge0_captured", r43_flags, timeout_s, "accepted", None, "TRACE guard_work"),
        ("r43", "neighbor_reachable_assert", r43_flags, timeout_s, "infer_failed", "No admitted call key avoids every guarded band", None),
        ("r43", "neighbor_reachable_num", r43_flags, timeout_s, "accepted", None, None),
        ("r43", "min_full_C", r43_flags, timeout_s, "accepted", None, "TRACE guard_work"),
        ("r43", "min_full_B", r43_flags, timeout_s, "infer_failed", "numerical abduction failed", "diagnostic_retry=flexible"),
        ("r43", "min_tri_C", r43_flags, timeout_s, "accepted", None, "TRACE guard_work"),
        ("r43", "min_tri_B", r43_flags, timeout_s, "infer_failed", "numerical abduction failed", "diagnostic_retry=flexible"),
        ("r43", "min_single_C", r43_flags, timeout_s, "accepted", None, "TRACE guard_work"),
        ("r43", "min_single_B", r43_flags, timeout_s, "infer_failed", "numerical abduction failed", "diagnostic_retry=flexible"),
        ("r43", "notest_C", r43_flags, timeout_s, "accepted", None, None),
        ("r43", "notest_B", r43_flags, timeout_s, "infer_failed", "numerical abduction failed", "diagnostic_retry=flexible"),
        ("default", "C_ind", def_flags, 60, "accepted", None, "TRACE guard_work"),
        ("default", "B_ge0", def_flags, 60, "infer_failed", "guarded numeric abduction exhausted its work limit", "guarded_abduction.work"),
        ("default", "B_ge_neg1", def_flags, 60, "infer_failed", "guarded numeric abduction exhausted its work limit", "guarded_abduction.work"),
        ("default", "B_stage1", def_flags, 60, "infer_failed", "guarded numeric abduction exhausted its work limit", "guarded_abduction.work"),
        ("default", "U_shift", def_flags, 60, "infer_failed", "guarded numeric abduction exhausted its work limit", "guarded_abduction.work"),
        ("default", "B_ge0_const_succ", def_flags, 60, "accepted", None, "TRACE guard_work"),
        ("default", "min_full_C", def_flags, 60, "accepted", None, "TRACE guard_work"),
        ("default", "min_full_B", def_flags, 60, "infer_failed", "guarded numeric abduction exhausted its work limit", "guarded_abduction.work"),
        ("default", "min_tri_C", def_flags, 60, "accepted", None, "TRACE guard_work"),
        ("default", "min_tri_B", def_flags, 60, "infer_failed", "guarded numeric abduction exhausted its work limit", "guarded_abduction.work"),
        ("default", "min_single_C", def_flags, 60, "accepted", None, "TRACE guard_work"),
        ("default", "min_single_B", def_flags, 60, "bounded_stall", "abd_simple.candidates", "abd_simple.candidates"),
        ("default", "notest_C", def_flags, 60, "accepted", None, None),
        ("default", "notest_B", def_flags, 60, "bounded_stall", "abd_simple.candidates", "abd_simple.candidates"),
    ]

    with TemporaryDirectory() as tmp:
        tmp_path = Path(tmp)
        for regime, name, flags, bound_s, expected_kind, expected_err, expected_trace in plan:
            early = refute_successors and name in SUCCESSOR_FAILURES
            if early:
                expected_kind, expected_err, expected_trace = "infer_failed", SUCCESSOR_ERROR, None
            gadt = tmp_path / f"{regime}_{name}.gadt"
            gadt.write_text(variants[name], encoding="utf-8")
            shape_out = tmp_path / f"{regime}_{name}.shape.json"
            check_log = tmp_path / f"{regime}_{name}.smt2"
            cmd = [
                str(probe_exe),
                "-shape_out", str(shape_out),
                "-check_log", str(check_log),
                "-trace", "-trace_answers", "-reached",
                *flags,
                str(gadt),
            ]
            proc = subprocess.Popen(
                cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                text=True, start_new_session=True,
            )
            timed_out = False
            def terminate_group():
                try:
                    os.killpg(proc.pid, signal.SIGTERM)
                except ProcessLookupError:
                    return proc.communicate()
                try:
                    return proc.communicate(timeout=5)
                except subprocess.TimeoutExpired:
                    try:
                        os.killpg(proc.pid, signal.SIGKILL)
                    except ProcessLookupError:
                        pass
                    return proc.communicate()

            try:
                stdout, stderr = proc.communicate(timeout=bound_s)
            except subprocess.TimeoutExpired:
                timed_out = True
                stdout, stderr = terminate_group()
            except BaseException:
                terminate_group()
                raise

            assert shape_out.exists(), (regime, name, "missing ShapeProbe JSON report (killed before flush)")
            shape = json.loads(shape_out.read_text(encoding="utf-8"))
            outcome = shape["compiler_outcome"]
            items = shape["items"]
            run_items = [it for it in items if it.get("name") == "run"]
            assert len(run_items) == 1, (regime, name, items)
            it = run_items[0]
            log_has_queries = check_log.exists() and bool(check_log.read_text(encoding="utf-8").strip())

            if expected_kind == "accepted":
                assert not timed_out and proc.returncode == 0, (regime, name, proc.returncode, stdout[-400:])
                assert outcome["status"] == "accepted", (regime, name, outcome)
                assert outcome["checker_obligations"] > 0 and outcome["checker_queries"] > 0, (regime, name, outcome)
                assert log_has_queries, (regime, name, "expected non-empty -check_log")
            elif expected_kind == "infer_failed":
                assert not timed_out and proc.returncode != 0, (regime, name, proc.returncode, stdout[-400:])
                assert outcome["status"] == "infer_failed", (regime, name, outcome)
                assert outcome["checker_obligations"] == 0 and outcome["checker_queries"] == 0, (regime, name, outcome)
                assert not log_has_queries, (regime, name, "unexpected non-empty -check_log on infer_failed")
                err_text = (outcome.get("error") or "") + "\n" + stdout
                assert expected_err in err_text, (regime, name, expected_err, err_text[-400:])
                if early:
                    check_successor(name, err_text, stderr)
                    assert it["ordinary_attempt_count"] == it["diagnostic_attempt_count"] == 0, it
            else:
                assert expected_kind == "bounded_stall"
                assert outcome["checker_obligations"] == 0 and outcome["checker_queries"] == 0, (regime, name, outcome)
                assert not log_has_queries, (regime, name, "unexpected non-empty -check_log on bounded_stall")
                assert it["ordinary_attempt_count"] >= 1, (regime, name, it)
                if timed_out:
                    assert outcome["status"] == "signal_terminated", (regime, name, outcome)
                    assert expected_err in stderr, (regime, name, expected_err, stderr[-400:])
                else:
                    assert outcome["status"] == "infer_failed", (regime, name, outcome)
                    err_text = (outcome.get("error") or "") + "\n" + stdout
                    assert "No answer in num" in err_text, (regime, name, err_text[-400:])

            if expected_trace is not None:
                assert expected_trace in stderr, (regime, name, expected_trace, stderr[-400:])

            diag_lines = [
                strip_times(l) for l in stderr.splitlines()
                if l.startswith("TRACE guard_work") or l.startswith("TRACE num_limit")
                or l.startswith("Strategies reached:")
            ]
            print(
                f"{regime:7s} {name:25s} timeout={str(timed_out):5s} rc={proc.returncode:3d} "
                f"status={str(outcome.get('status')):17s} "
                f"ord/diag=({it.get('ordinary_attempt_count')},{it.get('diagnostic_attempt_count')}) "
                f"chk=({outcome.get('checker_obligations')},{outcome.get('checker_queries')})"
            )
            for l in diag_lines[-3:]:
                print(f"    {l}")
    print(f"Verified all {len(plan)} ShapeProbe phase matrix entries.")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--compiler", type=Path)
    cli.add_argument("--shape-probe", type=Path)
    cli.add_argument("--refute-successors", action="store_true",
                     help="expect early successor refusals (#788, #879) instead of 3afa055's search limits")
    args = cli.parse_args()
    verify_symbolic()
    if args.compiler:
        check_compiler(args.compiler.resolve(strict=True), refute_successors=args.refute_successors)
    if args.shape_probe:
        run_shape_probe(args.shape_probe.resolve(strict=True), refute_successors=args.refute_successors)
