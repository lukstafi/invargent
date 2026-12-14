import InvarGenT.Shared.Returns

namespace InvarGenT.Runtime.Shared.Family
open AllRecursiveTypings OpeningClosure

variable {K W I : Type} (f : Family K W)

/-- Admission rules for staged proposals over an abstract key predicate
    `allowed`; relating `allowed` to an inferred compiler scheme is separate. -/
def rules (allowed : K → Prop) (base : K) (choose : I → Int → K) : Rules I Int where
  base r := ∃ w, f.post base r w
  admits i r := allowed (choose i r)
  post i r := ∃ w, f.post (choose i r) r w

variable {allowed : K → Prop} {base : K} {choose : I → Int → K}
    {pool seen : List I} {steps : Nat}
    (admit : allowed base) (trace : Trace (f.rules allowed base choose) pool steps seen)
include admit trace

theorem licensed_common {r} (ok : Common allowed f.post r) :
    (f.rules allowed base choose).possible seen r :=
  licensed _ (actual := Common allowed f.post)
    (fun _ all => all base admit) (fun i _ r all h => all (choose i r) h) trace _ ok

theorem licensed_return {V : Type} {inv : Invariant} {mode : Mode}
    {Γ : Env} {ext : External} {h : Heap V} {calls : Calls V} {δ : Store V} {e : InvarGenT.Expr}
    (accurate : AccurateAt mode inv ext h) (prims : ContractAt mode inv ext h calls)
    (env : Models (HasAt mode inv ext h) δ Γ)
    (deriv : ∀ k, allowed k → Judgment inv mode false Γ e (f.ty k))
    {r} (run : f.Returns h calls δ e r) : (f.rules allowed base choose).possible seen r :=
  f.licensed_common admit trace (f.every accurate prims env deriv run)

theorem licensed_opening {inv : Invariant} {c Γ x t} {a e : InvarGenT.Expr}
    (call : ∀ k, allowed k → Judgment inv .shared false Γ a (f.ty k))
    (consume : ∀ r, (f.rules allowed base choose).possible seen r →
      Judgment inv .shared c (Env.extend Γ [(x,.int r)]) e t) :
    Judgment inv .shared c Γ (.letIn (f.pat x) a e) t :=
  f.opening ⟨base,admit⟩ call fun r common => consume r (f.licensed_common admit trace common)

end InvarGenT.Runtime.Shared.Family
