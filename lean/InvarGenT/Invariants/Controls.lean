import InvarGenT.Invariants.Block
import InvarGenT.Retry

/- CheckerTest #80. The local functions have names 1 and 2. Variable 0
   is the pattern binder, 10 is need, and 11 supplies the Boolean True. -/
namespace InvarGenT.Invariants.Examples
open Formula Controls Runtime.Retry

def valuation (n : Int) : Val
  | .ty _ => Ty.bool
  | .num _ => n

def num (ρ : Val) (x : Nat) : Int := ρ (.num x)

private theorem forall_zero (p : Fin 0 → Prop) : (∀ j, p j) ↔ True := iff_true_intro (fun i => i.elim0)
private theorem exists_zero (p : Fin 0 → Prop) : ¬ ∃ j, p j := fun ⟨i,_⟩ => i.elim0
private theorem fits_bind (t : Ty) : Pat.Fits (.bind 0) t := .bind _ _

def pkt (x : Nat) := Annotation.data 0 Fin.elim0 [.var x]

theorem eval_pkt (ρ : Val) (x : Nat) : (pkt x).eval ρ = packet (ρ (.num x)) := rfl

def bad := single .wild 0 Fin.elim0 Fin.elim0 .reject

/-- With access to the invariant the wildcard arm can be declared dead
    precisely for a negative index. Without access it always fails. -/
theorem bad_iff (enabled : Bool) (ρ : Val) (Γ : Env) (x : Nat) :
    (checkDef nonnegative enabled ρ Γ bad (.arr (pkt x) .bool)).Holds ↔
      enabled = true ∧ num ρ x < 0 := by
  cases enabled <;>
    simp [num, forall_zero, exists_zero, fits_bind, List.lookup, checkDef, onArrows, bad, single, gen, Annotation.eval, eval_pkt, clauseGoal,
      Pat.up, Facts, nonnegative, packet]

theorem identity_ok (enabled : Bool) (ρ : Val) (Γ : Env) (x : Nat) :
    (checkDef nonnegative enabled ρ Γ identityFn (.arr (pkt x) (pkt x))).Holds := by
  cases enabled <;>
    simp [num, forall_zero, exists_zero, fits_bind, List.lookup, checkDef, onArrows, identityFn, single, gen, Annotation.eval, eval_pkt, clauseGoal,
      Pat.down, Pat.up, Facts, Env.extend]

theorem forward_iff (enabled : Bool) (ρ : Val) (Γ : Env) (x : Nat)
    (need : Γ 10 = consumes) :
    (checkDef nonnegative enabled ρ Γ fn (.arr (pkt x) .bool)).Holds ↔
      enabled = true ∨ 0 ≤ num ρ x := by
  cases enabled <;>
    simp [num, forall_zero, exists_zero, fits_bind, List.lookup, checkDef, onArrows, fn, forward, single, gen, Annotation.eval, eval_pkt, clauseGoal,
      Pat.down, Pat.up, Facts, Env.extend, need, consumes, nonnegative, packet]

  constructor
  · rintro ⟨_, _, ⟨rfl, _⟩, n, hn, eq, _⟩
    simp only [Ty.data.injEq, List.cons.injEq, true_and, and_true] at eq
    exact eq.symm ▸ hn
  · intro h
    exact ⟨_, _, ⟨rfl,rfl⟩, _, h, rfl, rfl⟩

def outer : Spec := ⟨[], [], .arr (pkt 0) (pkt 0)⟩
def localBad : Spec := ⟨[], [], .arr (pkt 0) .bool⟩
def localGood : Spec := ⟨[.num 1], [], .arr (pkt 1) .bool⟩

def inner := Scope.empty.resume outer
def done := Block.finish (.var 11)

def direct := Block.bind 2 localBad bad done
def inherited := Block.bind 1 outer identityFn direct
def quantified := Block.bind 1 outer identityFn (.bind 2 localGood fn done)

def start := base.push 11 (fun t => t = .bool)
def expected := Expected.written (valuation 0) .bool

def accepts (gate : Gate) (block : Block) : Prop :=
  Accepted Valid (block.goal gate nonnegative Scope.empty (valuation 0) start expected)

private theorem done_ok {gate : Gate} {C : Scope} {ρ : Val} {Γ : Env} (value : Γ 11 .bool) :
    (done.goal gate nonnegative C ρ Γ expected).Holds := by
  change True ∧ (gen nonnegative false Γ (.var 11) .bool).Holds
  exact ⟨trivial, (gen_iff ..).mpr (.var value)⟩

private theorem bad_value : Leaf bad ∧ bad.RecValue (some 2) := by
  simp [bad, single, Leaf, Expr.RecValue, forall_zero]

private theorem identity_value : Leaf identityFn ∧ identityFn.RecValue (some 1) := by
  simp [identityFn, single, Leaf, Expr.RecValue, forall_zero]

private theorem fn_value : Leaf fn ∧ fn.RecValue (some 2) := by
  simp [fn, forward, single, Leaf, Expr.RecValue, forall_zero]

private theorem vacuous (ρ : Val) (s : Spec) (h : s.guard = []) : s.admits ρ := by
  simp [Spec.admits, h]

theorem direct_iff (gate : Gate) : accepts gate direct ↔ gate Scope.empty localBad = true := by
  rw [accepts, ideal_iff, direct, Block.holds_bind]
  constructor
  · rintro ⟨_,w,check,_⟩
    exact ((bad_iff ..).mp (check w (vacuous _ _ rfl))).1
  · intro ok
    refine ⟨bad_value, valuation (-1), ?_, ⟨valuation 0, vacuous _ _ rfl⟩, done_ok rfl⟩
    intro u _
    exact (bad_iff ..).mpr ⟨ok, by change (-1 : Int) < 0; decide⟩

theorem inherited_iff (gate : Gate) : accepts gate inherited ↔ gate inner localBad = true := by
  rw [accepts, ideal_iff, inherited, Block.holds_bind]
  constructor
  · rintro ⟨_,_,_,_,cont⟩
    obtain ⟨_,z,check,_⟩ := Block.holds_bind.mp cont
    exact ((bad_iff ..).mp (check z (vacuous _ _ rfl))).1
  · intro ok
    refine ⟨identity_value, valuation (-1), fun _ _ => identity_ok ..,
      ⟨valuation 0, vacuous _ _ rfl⟩, Block.holds_bind.mpr ?_⟩
    refine ⟨bad_value, valuation 0, ?_, ⟨valuation 0, vacuous _ _ rfl⟩, done_ok rfl⟩
    intro u _
    exact (bad_iff ..).mpr ⟨ok, by change (-1 : Int) < 0; decide⟩

theorem quantified_iff (gate : Gate) : accepts gate quantified ↔ gate inner localGood = true := by
  rw [accepts, ideal_iff, quantified, Block.holds_bind]
  constructor
  · rintro ⟨_,_,_,_,cont⟩
    obtain ⟨_,_,check,_⟩ := Block.holds_bind.mp cont
    have negative := check (valuation (-1)) (vacuous _ _ rfl)
    exact ((forward_iff _ _ _ _ rfl).mp negative).resolve_right (by
      change ¬ (0 : Int) ≤ -1
      decide)
  · intro ok
    refine ⟨identity_value, valuation (-1), fun _ _ => identity_ok ..,
      ⟨valuation 0, vacuous _ _ rfl⟩, Block.holds_bind.mpr ?_⟩
    refine ⟨fn_value, valuation 0, ?_, ⟨valuation 0, vacuous _ _ rfl⟩, done_ok rfl⟩
    intro u _
    exact (forward_iff _ _ _ _ rfl).mpr (.inl ok)

/-- A faulty variant forgets names inherited from the enclosing definition. -/
def newOnly (C : Scope) (s : Spec) : Bool :=
  Scope.clear ⟨[], C.fresh s⟩ s.type.fv

theorem regression :
    ¬ accepts Scope.allow direct ∧ ¬ accepts Scope.allow inherited ∧
      accepts Scope.allow quantified := by
  rw [direct_iff, inherited_iff, quantified_iff]
  decide

theorem mutations :
    accepts (fun _ _ => true) direct ∧ ¬ accepts newOnly direct ∧
      accepts newOnly inherited ∧ ¬ accepts (fun _ _ => false) quantified := by
  rw [direct_iff, direct_iff, inherited_iff, quantified_iff]
  decide

theorem stronger_regression :
    ¬ accepts Scope.guardAware direct ∧ ¬ accepts Scope.guardAware inherited ∧
      accepts Scope.guardAware quantified := by
  rw [direct_iff, inherited_iff, quantified_iff]
  decide

/-- A fresh quantifier may shadow the old witness k in the definition.
    The continuation retains k. A witness in the result type alone also
    blocks permission for the entire definition. -/
theorem lexical :
    let shadow : Spec := ⟨[.num 0], [], .arr (pkt 0) .bool⟩
    let result : Spec := ⟨[.num 1], [], .arr (pkt 1) (pkt 0)⟩
    inner.allow shadow = true ∧
    (inner.inside shadow).allow localBad = true ∧
    (inner.resume shadow).allow localBad = false ∧
    inner.allow result = false := by decide

/-- A universally quantified type variable can denote an arrow. The
    generator still has no written arrow whose domain it can inspect. -/
theorem opaque_arrow (Γ : Env) :
    let ρ : Val := fun x => match x with
      | .ty _ => Ty.arr (packet (-1)) .bool
      | .num _ => (-1 : Int)
    ¬ (checkDef nonnegative true ρ Γ bad (.var 0)).Holds ∧
      (checkDef nonnegative true ρ Γ bad (.arr (pkt 0) .bool)).Holds := by
  intro ρ
  constructor
  · change ¬ (checkDef nonnegative false ρ Γ bad (.arr (pkt 0) .bool)).Holds
    rw [bad_iff]
    simp
  · exact (bad_iff ..).mpr ⟨rfl, by change (-1 : Int) < 0; decide⟩

end InvarGenT.Invariants.Examples
