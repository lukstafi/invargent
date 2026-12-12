import JCA.FixedSamples.Code
import JCA.FixedSamples.Guard

namespace JCA.FixedSamples
open Programs LinearExamples Pattern

variable {S X B : Type} {rank : S → Nat} {n m : Nat}

theorem empty_plain (a : Tree rank) (es : Samples rank X B) : Plain [] [] es := by
  let E := ([] : Constraint rank (X ⊕ Empty))
  have every (g : X → Tree rank) : projects E g := ⟨Empty.elim,by simp [E,Holds]⟩
  refine ⟨Empty,E,fun _ => ⟨⟨_,every (fun _ => a),by simp [Holds]⟩,by simp [Holds]⟩,?_⟩
  intro e _
  exact ⟨_,every (fun x => (e x).eval (fun _ => a)),fun _ => a,fun _ => rfl⟩

variable (only : ∀ s, rank s = 0) (a : Tree rank)

theorem code_linear (xs : List X) (code : X → Fin m → S) :
    Independent xs (fixed a :: examples only code) := by
  intro e mem
  have closed (x : X) : (e x).vars = [] := by
    rw [← blank_eq only]
    rcases List.mem_cons.mp mem with rfl|tail
    · cases a; rfl
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp tail
      rfl
  rw [Restricted.Linear,List.flatMap_eq_nil_iff.mpr (fun x _ => closed x)]
  exact List.nodup_nil

variable [DecidableEq S] (ss : Roster S)

include only ss in
/-- Exact threshold for forcing distinct varying inputs with an active
    all-a row and m further examples. The lower bound allows any single
    implication. The construction already works with empty sides. -/
theorem exact_count (n m : Nat) :
    (∃ es : Samples rank (Fin n) Empty,
      es.length = m ∧ Independent (coords n).items (fixed a :: es) ∧
      Plain [] [] (fixed a :: es) ∧ Requires [] [] (fixed a :: es) id a) ↔
      n + 1 ≤ ss.items.length ^ m := by
  constructor
  · rintro ⟨es,rfl,_,yes,req⟩
    have h := sample_lower only ss (coords n) id a (coords n) [] [] es
      (by simp [Holds]) yes req
    simpa [coords,Certificate.names] using h
  · intro bound
    let code := encode ss (label a) bound
    exact ⟨examples only code,List.length_ofFn,code_linear only a _ _,
      empty_plain a _,forces only a code (separates ss _ bound)⟩

end JCA.FixedSamples
