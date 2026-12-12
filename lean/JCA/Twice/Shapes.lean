import JCA.Twice.Reduction
import JCA.PairRun.Mass

namespace JCA.Twice
open Words hiding fee
open PairWords Pattern
open GroupRun (stride width_bound fee)
variable {A S : Type} {rank : S → Nat} {m k n : Nat}
    (s : Signature rank) (b : Letter rank) (f : A → Nat)

/-- Each term is ground, one blank, or two copies of g on a blank. -/
def Simple (p : Pattern rank Address) :=
  (∃ v, p = lift v) ∨ (∃ q, p = hole q) ∨ ∃ q, p = fields s.g q

def cellCost (n d : Nat) := stride n + 2*n + d + 12

def term (P : Wire n → Pattern rank Address) (x : Wire n) : Eqn rank Address :=
  ⟨hole (addr x),P x⟩

namespace Table
variable (t : Table A m k)

theorem simple (x) : Simple s (pattern s b f t x) := by
  cases x with
  | z | rest => exact .inr (.inl ⟨_,rfl⟩)
  | h i p =>
    rw [pattern,top]
    split
    · exact .inr (.inr ⟨_,rfl⟩)
    · exact .inl ⟨_,rfl⟩
  | y i p =>
    rcases cases_group i with ⟨d,rfl⟩|⟨j,r,rfl⟩
    · simp only [pattern,output,on_base,data]
      split
      · split
        · exact .inl ⟨_,rfl⟩
        · exact .inr (.inl ⟨_,rfl⟩)
      · exact .inr (.inl ⟨_,rfl⟩)
    · simp only [pattern,output,on_cell,role]
      repeat' first | exact Or.inr (Or.inl ⟨_,rfl⟩) | exact Or.inr (Or.inr ⟨_,rfl⟩) | split

def Short := ∀ i w, t.literal i = some w → w.length ≤ 1

variable {d : Nat} (le : ∀ a, f a ≤ d) (short : t.Short)
include le short

theorem data_size (i u) :
    Colouring.size (data s b f t i u) + 2 ≤ cellCost (extent m k) d := by
  simp only [data,cellCost]
  split
  · rename_i e
    subst u
    split
    · rename_i w h
      have small := Nat.le_trans (Code.length_bound s b f w d (fun a _ => le a))
        (Nat.mul_le_mul_left (d+3) (short i _ h))
      have := (base k i).isLt
      simp only [Colouring.size_lift,Tandem.Growth.nodes,PairRun.fixed_nodes]
      omega
    · simp [Colouring.size]
  · simp [Colouring.size]

theorem cost (x) :
    fee (term (pattern s b f t) x) ≤ cellCost (extent m k) d := by
  cases x with
  | z | rest => simp [term,fee,pattern,Colouring.size,cellCost]
  | h i p =>
    have bound := PairRun.marker_fee s b t.gates i p
    unfold fee marker at bound
    simp only [fee,term,pattern,top,Colouring.size,cellCost]
    cases e : desc t.gates i p.val <;>
      simp [e,Colouring.size,fields,step_size] at bound ⊢ <;> omega
  | y i p =>
    simp only [fee,term,pattern,Colouring.size,output]
    rcases cases_group i with ⟨i,rfl⟩ | ⟨j,r,rfl⟩
    · rw [on_base]
      have := data_size s b f t le short i p.val
      omega
    · simp only [on_cell,role,cellCost]
      repeat' split
      all_goals simp [fields,Colouring.size,step_size] <;> omega

end Table
end JCA.Twice
