import JCA.FixedSamples.Restrict
import JCA.FixedSamples.Guard

namespace JCA.FixedSamples
open Programs LinearExamples

inductive Result (Y : Type) where
  | nonlinear
  | impossible
  | success (answer : Y)

variable {S X B : Type} {rank : S → Nat}
    [DecidableEq S] [DecidableEq X]
    (only : ∀ s, rank s = 0) (base : Tree rank)
    (ss : Roster S) (xs : Roster X) (D C : Constraint rank X) (es : Samples rank X B)

abbrev Output (rank : S → Nat) (X : Type) (m : Nat) :=
  Constraint rank (X ⊕ Column S m)

def build : Output rank X es.length :=
  let c := reconstruct (points xs ss) ss (palette ss es.length)
    (links D) (links C) (allowed es) (label base)
  answer only xs.items (c ∘ Sum.inl)

theorem build_ok (linear : Independent xs.items es) (yes : solve ss xs D C es) :
    let E := build only base ss xs D C es
    Ordinary D C (projects E) ∧ LinearExamples.Covers es (projects E) :=
  feasible_answer only D C es base xs linear
    (reconstructed _ _ _ _ _ (label base) yes)

theorem build_size : (build only base ss xs D C es).length = xs.items.length :=
  List.length_map _

variable [DecidableEq B]

def synthesize : Result (Output rank X es.length) :=
  match guarded ss xs D C es with
  | none => .nonlinear
  | some false => .impossible
  | some true => .success (build only base ss xs D C es)

theorem synthesize_spec :
    match synthesize only base ss xs D C es with
    | .nonlinear => ¬Independent xs.items es
    | .impossible => Independent xs.items es ∧ ¬Plain D C es
    | .success E => Independent xs.items es ∧ Ordinary D C (projects E) ∧
        LinearExamples.Covers es (projects E) ∧ E.length = xs.items.length := by
  unfold synthesize guarded
  by_cases linear : independent xs es
  · rw [if_pos linear]
    have ok := (independent_iff only xs es).mp linear
    cases h : solve ss xs D C es with
    | false =>
      exact ⟨ok,fun yes => Bool.false_ne_true
        (h.symm.trans ((solve_iff ss xs D C es only base ok).mpr yes))⟩
    | true =>
      obtain ⟨a,b⟩ := build_ok only base ss xs D C es ok h
      exact ⟨ok,a,b,build_size ..⟩
  · rw [if_neg linear]
    exact mt (independent_iff only xs es).mpr linear

theorem synthesize_iff :
    (∃ E, synthesize only base ss xs D C es = .success E) ↔
      Independent xs.items es ∧ Plain D C es := by
  rw [← guarded_iff ss xs D C es only base,synthesize]
  cases guarded ss xs D C es with
  | none => simp
  | some b => cases b <;> simp

end JCA.FixedSamples
