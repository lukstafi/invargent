import InvarGenT.Shared.Family

namespace InvarGenT.Runtime.Shared.Family
open AllRecursiveTypings

variable {K W V : Type} (f : Family K W) {inv : Invariant} {mode : Mode}
    {Γ : Env} {ext : External} {h : Heap V} {calls : Calls V}
    {δ : Store V} {e : Expr} {allowed : K → Prop}

def Returns (h : Heap V) (calls : Calls V) (δ : Store V) (e : Expr) (r : Int) :=
  ∃ v fields, Eval h calls δ e v ∧ h v = .block f.ctor fields ∧
    h (fields ⟨0,Nat.zero_lt_succ 0⟩) = .integer r

/-- The package is the unique constructor producing this public type.
    Other constructors of unrelated families may occur in the heap. -/
def Exclusive (h : Heap V) :=
  ∀ v k fields, h v = .block k fields → ∀ a j, k.result a = f.ty j → k = f.ctor

theorem contents {v j} (only : f.Exclusive h) (value : HasAt mode inv ext h v (f.ty j)) :
    ∃ fields r, h v = .block f.ctor fields ∧ h (fields ⟨0,Nat.zero_lt_succ 0⟩) = .integer r := by
  have frame := value.observe
  generalize shape : h v = nd at frame
  generalize eq : f.ty j = t at frame
  cases frame with
  | @block k fields a b _ children =>
    obtain rfl := only v k fields shape a j eq.symm
    exact ⟨fields,b.1,rfl,(children _).integer⟩
  | _ => contradiction

theorem observes {v fields r k}
    (has : HasAt mode inv ext h v (f.ty k)) (node : h v = .block f.ctor fields)
    (visible : h (fields ⟨0,Nat.zero_lt_succ 0⟩) = .integer r) :
    ∃ w, f.post k r w := by
  have frame := has.observe
  rw [node] at frame
  generalize eq : f.ty k = t at frame
  cases frame with
  | block j pair post children =>
    obtain rfl := f.ty_eq.mp eq
    obtain rfl := (children ⟨0,Nat.zero_lt_succ 0⟩).read visible
    exact ⟨pair.2,post⟩

/-- Heap-level shared-result observation: if one block carries the package
    constructor and an integer field, and has `f.ty k` for every `k` in the
    abstract predicate `allowed`, then `r` satisfies `Common allowed f.post`. -/
theorem observes_all {v fields r}
    (has : ∀ k, allowed k → HasAt mode inv ext h v (f.ty k))
    (node : h v = .block f.ctor fields)
    (visible : h (fields ⟨0,Nat.zero_lt_succ 0⟩) = .integer r) :
    Common allowed f.post r :=
  fun k hk => f.observes (has k hk) node visible

/- The derivation premise takes an abstract `allowed` predicate; connecting
   `allowed` to a compiler scheme's admission fibre is a separate obligation. -/
variable (accurate : AccurateAt mode inv ext h) (prims : ContractAt mode inv ext h calls)
    (env : Models (HasAt mode inv ext h) δ Γ)
    (deriv : ∀ k, allowed k → Judgment inv mode false Γ e (f.ty k))

include accurate prims env deriv

theorem every {r} (run : f.Returns h calls δ e r) : Common allowed f.post r := by
  obtain ⟨v,fields,ev,node,visible⟩ := run
  exact f.observes_all (fun k hk => ev.preserves accurate prims env (deriv k hk)) node visible

/-- Stronger conclusion when `allowed` is inhabited and `f.ctor` is the
    exclusive constructor for `f.ty` on `h`: any terminating evaluation of `e`
    returns a package block carrying a unique integer `r` that satisfies
    `Common allowed f.post r`. -/
theorem terminating (sat : ∃ k, allowed k) (only : f.Exclusive h)
    {v} (run : Eval h calls δ e v) :
    ∃ fields r, h v = .block f.ctor fields ∧
      h (fields ⟨0,Nat.zero_lt_succ 0⟩) = .integer r ∧ Common allowed f.post r := by
  obtain ⟨k,hk⟩ := sat
  obtain ⟨fields,r,node,visible⟩ :=
    f.contents only (run.preserves accurate prims env (deriv k hk))
  exact ⟨fields,r,node,visible,f.every accurate prims env deriv ⟨v,fields,run,node,visible⟩⟩

theorem paired {a b : K} (ha : allowed a) (hb : allowed b)
    {r} (run : f.Returns h calls δ e r) :
    ∃ u v, f.post a r u ∧ f.post b r v :=
  ErasedOpenings.paired (post := f.post)
    (fun k _ adm result => f.every accurate prims env deriv result k adm) ha hb run

theorem probes {r} (run : f.Returns h calls δ e r) (select : Int → K)
    (legal : allowed (select r)) : ∃ w, f.post (select r) r w :=
  (all_probes allowed f.post r).mp (f.every accurate prims env deriv run) select legal

end InvarGenT.Runtime.Shared.Family
