import JCA.PairWords.Reduction

namespace JCA.Twice
open Words PairWords
variable {A : Type} {m k : Nat}

/-- Use only products and ground pins. -/
structure Table (A : Type) (m k : Nat) where
  x : Fin k → Fin m
  y : Fin k → Fin m
  z : Fin k → Fin m
  literal : Fin m → Option (List A)

namespace Table
variable (t : Table A m k)

def gates (j : Fin k) : Gate A (Fin m) := .product (t.x j) (t.y j) (t.z j)

structure Solves (σ : Fin m → List A) : Prop where
  products : ∀ j, (t.gates j).Holds σ
  constants : ∀ i w, t.literal i = some w → σ i = w

def Yes := ∃ σ, t.Solves σ

end Table

abbrev Gates (A : Type) (m k : Nat) := Fin k → Gate A (Fin m)

def word : Gate A (Fin m) → List A
  | .letter a .. => [a]
  | _ => []

/-- The extra name at a letter gate denotes its singleton word.
    Unit multiplies two copies of the empty word. -/
def table (gs : Gates A m k) : Table A (m+k) k where
  x j := match gs j with
    | .product x .. => Fin.castAdd k x
    | _ => Fin.natAdd m j
  y j := match gs j with
    | .unit _ => Fin.natAdd m j
    | g => Fin.castAdd k (right g)
  z j := Fin.castAdd k (result (gs j))
  literal := Fin.addCases (fun _ => none) fun j => some (word (gs j))

theorem table_iff (gs : Gates A m k) :
    (table gs).Yes ↔ ∃ σ, ∀ j, (gs j).Holds σ := by
  constructor
  · rintro ⟨τ,h⟩
    refine ⟨fun i => τ (Fin.castAdd k i),fun j => ?_⟩
    have mark := h.constants (Fin.natAdd m j) (word (gs j)) (by simp [table,Fin.addCases_right])
    have eq := h.products j
    cases e : gs j <;>
      simp [Table.gates,table,e,Gate.Holds,mark,result,right,word] at eq ⊢ <;> exact eq
  · rintro ⟨σ,h⟩
    refine ⟨Fin.addCases σ (fun j => word (gs j)),fun j => ?_,?_⟩
    · have eq := h j
      cases e : gs j <;>
        simp [Table.gates,table,e,Gate.Holds,result,right,word,
          Fin.addCases_left,Fin.addCases_right] at eq ⊢ <;> exact eq
    · intro i
      cases i using Fin.addCases <;>
        simp [table,Fin.addCases_left,Fin.addCases_right]

end JCA.Twice
