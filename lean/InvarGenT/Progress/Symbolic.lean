import InvarGenT.Progress.Alternatives
import InvarGenT.Progress.Reads

namespace InvarGenT.Progress.Screen
open Indexed

/-- Recover arithmetic from the erased guard. This ignores all index
    annotations on references, even if the term is a bad annotation. -/
def term (Γ : Indexed.Locals) : Expr → Option Indexed.Num
  | .lit n => some (.lit n)
  | .var x =>
    match Γ.lookup x with
    | some (.int n) => some n
    | _ => none
  | .add a b => do
    let m ← term Γ a
    let n ← term Γ b
    pure (.app Op.add m n)
  | .scale k a => do
    let m ← term Γ a
    pure (.app Op.mul (.lit k) m)
  | _ => none

theorem term_sound {Γ e t} (h : term Γ e = some t) (ρ : Val) :
    Computes (ground ρ Γ) e (val ρ t) := by
  induction e generalizing t with
  | var x =>
    rw [term] at h
    split at h
    · rename_i lookup
      cases h
      exact .var (by rw [lookup_ground,lookup]; rfl)
    · contradiction
  | lit n => cases h; exact .lit _
  | add a b l r =>
    rw [term] at h
    obtain ⟨_,m,h⟩ := Option.bind_eq_some.mp h
    obtain ⟨_,n,h⟩ := Option.bind_eq_some.mp h
    cases h
    exact .add (l m) (r n)
  | scale k a ih =>
    rw [term] at h
    obtain ⟨_,m,h⟩ := Option.bind_eq_some.mp h
    cases h
    exact .scale k (ih m)
  | _ => contradiction

def comparisons (Γ : Indexed.Locals) : {m : Nat} → (Fin m → Expr) → (Fin m → Expr) → Option Row
  | 0, _, _ => some []
  | _+1, l, r => do
    let a ← term Γ (l 0)
    let b ← term Γ (r 0)
    let tail ← comparisons Γ (fun i => l i.succ) (fun i => r i.succ)
    pure ((a,b)::tail)

theorem comparisons_sound {Γ m} {l r : Fin m → Expr} {row ρ}
    (h : comparisons Γ l r = some row) (yes : trueRow ρ row) :
    ∀ j, Matrix.trueAt (ground ρ Γ) (l j) (r j) := by
  induction m generalizing row with
  | zero => exact fun j => Fin.elim0 j
  | succ m ih =>
    rw [comparisons] at h
    obtain ⟨_,a,h⟩ := Option.bind_eq_some.mp h
    obtain ⟨_,b,h⟩ := Option.bind_eq_some.mp h
    obtain ⟨_,tail,h⟩ := Option.bind_eq_some.mp h
    cases h
    intro j
    induction j using Fin.cases with
    | zero => exact ⟨_,_,term_sound a ρ,term_sound b ρ,yes _ (.head _)⟩
    | succ j =>
      exact ih (l := fun i => l i.succ) (r := fun i => r i.succ) tail
        (fun _ m => yes _ (.tail _ m)) j

end InvarGenT.Progress.Screen
