import InvarGenT.Shared.Family

namespace InvarGenT.Runtime.Shared.Family
open AllRecursiveTypings

variable {K W V : Type} (f : Family K W) {inv : Invariant} {mode : Mode}
    {Γ : Env} {ext : External} {h : Heap V} {calls : Calls V}
    {δ : Store V} {e : Expr} {allowed : K → Prop}

def Returns (h : Heap V) (calls : Calls V) (δ : Store V) (e : Expr) (r : Int) :=
  ∃ v fields, Eval h calls δ e v ∧ h v = .block f.ctor fields ∧
    h (fields ⟨0,Nat.zero_lt_succ 0⟩) = .integer r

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

variable (accurate : AccurateAt mode inv ext h) (prims : ContractAt mode inv ext h calls)
    (env : Models (HasAt mode inv ext h) δ Γ)
    (deriv : ∀ k, allowed k → Judgment inv mode false Γ e (f.ty k))

include accurate prims env deriv

theorem every {r} (run : f.Returns h calls δ e r) : Common allowed f.post r := by
  obtain ⟨v,fields,ev,node,visible⟩ := run
  exact fun k hk => f.observes (ev.preserves accurate prims env (deriv k hk)) node visible

theorem paired {a b : K} (ha : allowed a) (hb : allowed b)
    {r} (run : f.Returns h calls δ e r) :
    ∃ u v, f.post a r u ∧ f.post b r v :=
  ErasedOpenings.paired (post := f.post)
    (fun k _ adm result => f.every accurate prims env deriv result k adm) ha hb run

theorem probes {r} (run : f.Returns h calls δ e r) (select : Int → K)
    (legal : allowed (select r)) : ∃ w, f.post (select r) r w :=
  (all_probes allowed f.post r).mp (f.every accurate prims env deriv run) select legal

end InvarGenT.Runtime.Shared.Family
