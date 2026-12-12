import InvarGenT.Symbolic.Clean
import InvarGenT.Symbolic.Witness
import InvarGenT.Symbolic.Solver

namespace InvarGenT.Symbolic.SortModel
open Form
variable {M : SortModel}

def prepare (n : Nat) (p : Form M.language) := clean (simplify n p)

theorem prepare_iff (n : Nat) (p : Form M.language) (w : M.World) (ρ : Values M.language) :
    Holds w ρ (prepare n p) ↔ Holds w ρ p :=
  (clean_iff ..).trans (simplify_iff ..)

/-- Check the simplified formula, then check the strengthened version
    when residual variables require term witnesses. -/
def diagnose (solve : Request M.language → Result) (n : Nat) (terms : Bool)
    (p : Form M.language) :=
  let q := prepare n p
  check M.constants solve q &&
    (!terms || check M.constants solve (strengthen (fun _ => true) q))

theorem accepted {solve : Request M.language → Result} (trust : Trusted solve)
    {n : Nat} {terms : Bool} {p : Form M.language} (ok : diagnose solve n terms p)
    (w : M.World) (ρ : Values M.language) : Holds w ρ p :=
  (prepare_iff ..).mp (Symbolic.sound trust ((Bool.and_eq_true ..).mp ok).1 w ρ)

theorem witnessed {solve : Request M.language → Result} (trust : Trusted solve)
    {n : Nat} {p : Form M.language} (ok : diagnose solve n true p)
    (base : Values M.language) (w : M.World) (ρ : Values M.language) :
    Fixed (fun _ => true) base w ρ (prepare n p) := by
  have h := ((Bool.and_eq_true ..).mp ok).2
  simp only [Bool.not_true,Bool.false_or] at h
  exact strengthen_fixed _ _ _ _ _ (Symbolic.sound trust h w ρ)

theorem finite_iff (d : Finite M.language) (base : M.World) (n : Nat)
    (terms : Bool) (p : Form M.language) :
    diagnose d.solve n terms p ↔
    Safe [] (prepare n p) ∧ (∀ w ρ, Holds w ρ p) ∧
      (terms → Safe [] (strengthen (fun _ => true) (prepare n p)) ∧
        ∀ w ρ, Holds w ρ (strengthen (fun _ => true) (prepare n p))) := by
  cases terms <;> simp [diagnose,d.check_iff _ base,prepare_iff,and_assoc]

theorem supplied_sound {solve : Request M.language → Result} (trust : Trusted solve)
    {n : Nat} {terms : Bool} {p q : Form M.language} {b : Binding M.language}
    {scope xs : List Name} (scopeOk : supply scope xs b q = some p)
    (ok : diagnose solve n terms p) (w : M.World) (ρ : Values M.language) :
    Holds w ρ (.ex (b.name :: xs) q) :=
  supply_sound scopeOk w ρ (accepted trust ok w ρ)

end InvarGenT.Symbolic.SortModel
