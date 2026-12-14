import InvarGenT.Shared.Mixed
import InvarGenT.Native.Preservation
import «thesis-review-34»
import «thesis-review-36»

namespace InvarGenT.Runtime.Shared
open InvarGenT.Rational AllRecursiveTypings

section ReviewBridges

variable {K W V : Type} (f : Family K W) {inv : Invariant} {mode : Mode}
    {Γ : Env} {ext : External} {h : Heap V} {calls : Calls V}
    {δ : Store V} {e : Expr} {allowed : K → Prop}
    (accurate : AccurateAt mode inv ext h) (prims : ContractAt mode inv ext h calls)
    (env : Models (HasAt mode inv ext h) δ Γ)
    (deriv : ∀ k, allowed k → Judgment inv mode false Γ e (f.ty k))

include accurate prims env deriv

/-- Discharges the `typed` premise of review 34's `open_again` directly from
    `Family.every`. -/
theorem open_again_return {first : K} {choose : Int → K}
    (beginAt : allowed first)
    (covered : ∀ r w, f.post first r w → allowed (choose r))
    {r} (run : f.Returns h calls δ e r) :
    ∃ u v, f.post first r u ∧ f.post (choose r) r v :=
  ResultDependentKeys.open_again
    (fun k hk _ hr => f.every accurate prims env deriv hr k hk)
    beginAt covered r run

/-- Discharges the `typed` premise of review 36's `conditional_sound` when
    every result-dependent admission `adm r k` implies the fixed-argument
    admission `allowed k`. -/
theorem conditional_return {base : Int → Prop} {adm : Int → K → Prop}
    (first : ∀ r, f.Returns h calls δ e r → base r)
    (incl : ∀ r k, adm r k → allowed k)
    {r} (run : f.Returns h calls δ e r) :
    ComponentKeys.conditional base adm (fun r k => ∃ w, f.post k r w) r :=
  ComponentKeys.conditional_sound (f.Returns h calls δ e) base adm
    (fun r k => ∃ w, f.post k r w) first
    (fun r hr k hk => f.every accurate prims env deriv hr k (incl r k hk))
    r run

end ReviewBridges

section NativeBridges

variable {K W V : Type} (f : Family K W) {inv : Invariant} {ext : External}
    {h : Heap V} {calls : Calls V} {δ : Store V} {Γ : Env} {e : Expr}
    {allowed : K → Prop}

/-- Overflow-free signed-word executions (`s = ⟨w, false⟩`) satisfy the
    shared-result lemma in both `.single` and `.shared` modes via `Run.clean`. -/
theorem native_clean_every {mode : Mode} {w : Nat}
    (accurate : AccurateAt mode inv ext h) (prims : ContractAt mode inv ext h calls)
    (env : Models (HasAt mode inv ext h) δ Γ)
    (deriv : ∀ k, allowed k → Judgment inv mode false Γ e (f.ty k))
    {v fields r} (run : Native.Run ⟨w, false⟩ h calls δ e v)
    (node : h v = .block f.ctor fields)
    (visible : h (fields ⟨0, Nat.zero_lt_succ 0⟩) = .integer r) :
    Common allowed f.post r :=
  f.every accurate prims env deriv ⟨v, fields, run.clean, node, visible⟩

theorem native_clean_terminating {mode : Mode} {w : Nat}
    (accurate : AccurateAt mode inv ext h) (prims : ContractAt mode inv ext h calls)
    (env : Models (HasAt mode inv ext h) δ Γ)
    (deriv : ∀ k, allowed k → Judgment inv mode false Γ e (f.ty k))
    (sat : ∃ k, allowed k) (only : f.Exclusive h)
    {v} (run : Native.Run ⟨w, false⟩ h calls δ e v) :
    ∃ fields r, h v = .block f.ctor fields ∧
      h (fields ⟨0, Nat.zero_lt_succ 0⟩) = .integer r ∧ Common allowed f.post r :=
  f.terminating accurate prims env deriv sat only run.clean

private theorem view_block_inv (s : Native.Config) {v : V} {k : Ctor} {fields : Fin k.arity → V}
    (hv : s.view h v = .block k fields) : h v = .block k fields := by
  unfold Native.Config.view at hv
  cases eq : h v <;> rw [eq] at hv <;> simp [Native.Config.node] at hv
  rcases hv with ⟨rfl, hfs⟩
  have : _ = fields := eq_of_heq hfs
  subst this
  rfl

private theorem view_integer_inv (s : Native.Config) {v : V} {r : Int}
    (hv : s.view h v = .integer r) : h v = .integer r := by
  unfold Native.Config.view at hv
  cases eq : h v <;> rw [eq] at hv <;> simp [Native.Config.node] at hv
  subst hv
  rfl

/-- Statically range-checked signed-word executions (`s = ⟨w, true⟩` or any `s`)
    satisfy the shared-result lemma in `.single` mode (`Typed`) directly from
    `Native.Run.preserves` and `Family.observes_all` on `s.view h`. -/
theorem native_checked_every {s : Native.Config}
    (accurate : Accurate inv ext (s.view h)) (prims : Contract inv ext (s.view h) calls)
    (env : Models (Has inv ext (s.view h)) δ Γ)
    (deriv : ∀ k, allowed k → Typed inv false Γ (s.shadow e) (f.ty k))
    {v fields r} (run : Native.Run s h calls δ e v)
    (node : h v = .block f.ctor fields)
    (visible : h (fields ⟨0, Nat.zero_lt_succ 0⟩) = .integer r) :
    Common allowed f.post r :=
  f.observes_all (fun k hk => (run.preserves accurate prims env (deriv k hk)).2)
    (s.block node) (s.integer visible)

theorem native_checked_terminating {s : Native.Config}
    (accurate : Accurate inv ext (s.view h)) (prims : Contract inv ext (s.view h) calls)
    (env : Models (Has inv ext (s.view h)) δ Γ)
    (deriv : ∀ k, allowed k → Typed inv false Γ (s.shadow e) (f.ty k))
    (sat : ∃ k, allowed k) (only : f.Exclusive (s.view h))
    {v} (run : Native.Run s h calls δ e v) :
    ∃ fields r, h v = .block f.ctor fields ∧
      h (fields ⟨0, Nat.zero_lt_succ 0⟩) = .integer r ∧ Common allowed f.post r := by
  obtain ⟨k, hk⟩ := sat
  obtain ⟨fields, r, node, visible⟩ :=
    f.contents only (run.preserves accurate prims env (deriv k hk)).2
  exact ⟨fields, r, view_block_inv s node, view_integer_inv s visible,
    f.observes_all (fun j hj => (run.preserves accurate prims env (deriv j hj)).2) node visible⟩

end NativeBridges

section NegativeControls

/-! ### Control 1: single evaluation versus independent calls -/

namespace IndependentCalls

def allowed (k : Int) : Prop := -8 ≤ k ∧ k ≤ -3

def fam : Family Int Unit where
  tag := 2
  code k := [k]
  injective eq := by simpa using eq
  post k r _ := k ≤ r ∧ r ≤ k + 6

inductive Addr where
  | supplier
  | zero
  | neg2
  | neg3
  | pkg (b : Bool)

def heap : Heap Addr
  | .supplier => .primitive 0
  | .zero => .integer 0
  | .neg2 => .integer (-2)
  | .neg3 => .integer (-3)
  | .pkg true => .block fam.ctor (fun _ => .neg2)
  | .pkg false => .block fam.ctor (fun _ => .neg3)

def ext : External := fun x a b =>
  x = 0 ∧ ∃ k, allowed k ∧ a = .int 0 ∧ b = fam.ty k

def calls : Calls Addr := fun x a b =>
  x = 0 ∧ a = .zero ∧ (b = .pkg true ∨ b = .pkg false)

def store : Store Addr := fun _ => .supplier
def Γ : Env := fun x t => x = 0 ∧ ∃ k, allowed k ∧ t = .arr (.int 0) (fam.ty k)
def callExpr : Expr := .app (.var 0) (.lit 0)
def trivialInv : Invariant := fun _ => True

theorem models_env : Models (HasAt .single trivialInv ext heap) store Γ := by
  rintro x t ⟨rfl, k, hk, rfl⟩
  exact HasAt.close (.primitive ⟨rfl, k, hk, rfl, rfl⟩)

theorem contract_ok : ContractAt .single trivialInv ext heap calls := by
  rintro x u v a b ⟨rfl, k, hk, rfl, rfl⟩ _ ⟨_, _, rfl | rfl⟩
  · exact HasAt.close (.block (k := fam.ctor) (fields := fun _ => Addr.neg2)
      k (-2, ()) (by change k ≤ (-2 : Int) ∧ (-2 : Int) ≤ k + 6; unfold allowed at hk; omega)
      (fun _ => HasAt.close (.integer _)))
  · exact HasAt.close (.block (k := fam.ctor) (fields := fun _ => Addr.neg3)
      k (-3, ()) (by change k ≤ (-3 : Int) ∧ (-3 : Int) ≤ k + 6; unfold allowed at hk; omega)
      (fun _ => HasAt.close (.integer _)))

theorem deriv_ok (k : Int) (hk : allowed k) :
    Judgment trivialInv .single false Γ callExpr (fam.ty k) :=
  .app (.var ⟨rfl, k, hk, rfl⟩) (.lit 0)

/-- An integer-payload analogue of `two_result_interval.gadt`: the same call
    expression can evaluate to two distinct integers `-2` and `-3`, both in
    the common intersection `[-3, -2]`. The shared-result lemma pins one
    returned integer per evaluation, not across independent calls. -/
theorem independent_calls_differ :
    fam.Returns heap calls store callExpr (-2) ∧
    fam.Returns heap calls store callExpr (-3) ∧
    Common allowed fam.post (-2) ∧
    Common allowed fam.post (-3) ∧
    ((-2 : Int) ≠ -3) := by
  have r1 : fam.Returns heap calls store callExpr (-2) :=
    ⟨.pkg true, fun _ => .neg2, .call (.var 0) (.lit rfl) rfl ⟨rfl, rfl, Or.inl rfl⟩, rfl, rfl⟩
  have r2 : fam.Returns heap calls store callExpr (-3) :=
    ⟨.pkg false, fun _ => .neg3, .call (.var 0) (.lit rfl) rfl ⟨rfl, rfl, Or.inr rfl⟩, rfl, rfl⟩
  have acc : AccurateAt .single trivialInv ext heap := fun _ _ _ => trivial
  exact ⟨r1, r2, fam.every acc contract_ok models_env deriv_ok r1,
    fam.every acc contract_ok models_env deriv_ok r2, by decide⟩

end IndependentCalls

/-! ### Control 2: non-exclusive constructor boundary -/

namespace NonExclusive

def fam : Family Int Unit where
  tag := 3
  code k := [k]
  injective eq := by simpa using eq
  post _ _ _ := False

/-- A second constructor producing the exact same `Ty.data 3 [] [k]` without
    enforcing `fam.post`. -/
def altCtor : Ctor where
  arity := 1
  Public := Int
  Hidden := Int
  guard _ _ := True
  result k := fam.ty k
  datatype k := ⟨3, [], [k], rfl⟩
  field _ r _ := .int r

inductive Addr where | zero | alt

def heap : Heap Addr
  | .zero => .integer 0
  | .alt => .block altCtor (fun _ => .zero)

def noCalls : Calls Addr := fun _ _ _ => False
def noExt : External := fun _ _ _ => False
def store : Store Addr := fun _ => .zero
def emptyΓ : Env := fun _ _ => False
def expr : Expr := .ctor altCtor (fun _ => .lit 0)
def allowed (k : Int) : Prop := k = 0

/-- Without `Exclusive h`, an actual `Eval` of a well-typed expression at
    every admitted `fam.ty k` can return a block of another constructor and
    fail `Common allowed fam.post`. -/
theorem non_exclusive_block :
    (∃ k, allowed k) ∧
    (∀ k, allowed k → Judgment (fun _ => True) .single false emptyΓ expr (fam.ty k)) ∧
    Eval heap noCalls store expr .alt ∧
    heap .alt = .block altCtor (fun _ => .zero) ∧
    ¬ fam.Exclusive heap ∧
    ¬ Common allowed fam.post 0 := by
  refine ⟨⟨0, rfl⟩, ?_, ?_, rfl, ?_, ?_⟩
  · intro k hk
    subst hk
    exact .ctor (k := altCtor) (0 : Int) (0 : Int) trivial fun _ => .lit 0
  · exact .block (ws := fun _ => Addr.zero) (fun _ => .lit rfl) rfl
  · intro excl
    have eq : altCtor = fam.ctor := excl .alt altCtor (fun _ => Addr.zero) rfl (0 : Int) 0 rfl
    have hab : ∃ a b, altCtor.guard a b := ⟨(0 : Int), (0 : Int), trivial⟩
    rw [eq] at hab
    exact hab.choose_spec.choose_spec
  · intro hcommon
    obtain ⟨_, bad⟩ := hcommon 0 rfl
    exact bad

end NonExclusive

/-! ### Control 3: empty admission boundary -/

theorem empty_allowed_vacuous :
    let fam : Family Int Unit :=
      { tag := 4, code := fun k => [k], injective := by intro a b h; simpa using h,
        post := fun _ _ _ => False }
    let h : Heap Unit := fun _ => .integer 0
    let noCalls : Calls Unit := fun _ _ _ => False
    let emptyΓ : Env := fun _ _ => False
    (∀ k, (fun _ => False) k → Judgment (fun _ => True) .single false emptyΓ (.lit 0) (fam.ty k)) ∧
    Eval h noCalls (fun _ => ()) (.lit 0) () ∧
    (∀ fields, h () ≠ .block fam.ctor fields) := by
  refine ⟨fun _ f => f.elim, .lit rfl, fun _ eq => by cases eq⟩

/-! ### Control 4: old false `max` package (review 39 / #360 / #7) -/

def falseMaxPostInt (k r m : Int) : Prop :=
  m = max (k - 1) (1 - k) ∧ r ≤ m

theorem false_max_no_witness_int : ¬ ∃ m : Int, falseMaxPostInt 1 1 m := by
  rintro ⟨m, eq, le⟩
  omega

theorem false_max_passes_endpoints_and_zero :
    (∃ m, falseMaxPostInt 0 1 m) ∧
    (∃ m, falseMaxPostInt 2 1 m) ∧
    (∀ k, 0 ≤ k → k ≤ 2 → ∃ m, falseMaxPostInt k 0 m) := by
  refine ⟨⟨1, by unfold falseMaxPostInt; omega⟩, ⟨1, by unfold falseMaxPostInt; omega⟩, ?_⟩
  intro k lo hi
  exact ⟨max (k - 1) (1 - k), rfl, by omega⟩

def falseMaxPostQ (A : Axis) (k : A.Q.V) (r : Int) (m : A.Q.V) : Prop :=
  A.Q.le (A.Q.add k (A.Q.cast (-1))) m ∧
  A.Q.le (A.Q.add (A.Q.cast 1) (A.Q.neg k)) m ∧
  (m = A.Q.add k (A.Q.cast (-1)) ∨ m = A.Q.add (A.Q.cast 1) (A.Q.neg k)) ∧
  A.Q.le (A.Q.cast r) m

theorem false_max_no_witness_q (A : Axis) : ¬ ∃ m : A.Q.V, falseMaxPostQ A (A.Q.cast 1) 1 m := by
  rintro ⟨m, _, _, eq | eq, le⟩
  · rw [eq, A.Q.cast_add] at le
    have h := (A.Q.cast_le 1 (1 + -1)).mp le
    omega
  · rw [eq, A.Q.neg_cast, A.Q.cast_add] at le
    have h := (A.Q.cast_le 1 (1 + -1)).mp le
    omega

def falseMaxFamily : Family Int Int where
  tag := 5
  code k := [k]
  injective eq := by simpa using eq
  post := falseMaxPostInt

/-- At key `1`, packing the integer literal `1` into the `836ea83` false `max`
    package has no typing derivation in either mode. -/
theorem false_max_untypable {inv : Invariant} {mode : Mode} {c : Bool} {Γ : Env}
    (deriv : Judgment inv mode c Γ (.ctor falseMaxFamily.ctor (fun _ => .lit 1))
      (falseMaxFamily.ty 1)) : False := by
  generalize eq : falseMaxFamily.ty 1 = t at deriv
  cases deriv with
  | ctor k pair guard fields =>
    obtain rfl := falseMaxFamily.ty_eq.mp eq
    have f0 : Judgment inv mode false Γ (.lit 1) (.int pair.1) :=
      fields ⟨0, Nat.zero_lt_succ 0⟩
    generalize hlit : Ty.int pair.1 = u at f0
    cases f0
    have h1 : pair.1 = 1 := Ty.int.inj hlit
    change falseMaxPostInt 1 pair.1 pair.2 at guard
    rw [h1] at guard
    exact false_max_no_witness_int ⟨pair.2, guard⟩

end NegativeControls
end InvarGenT.Runtime.Shared
