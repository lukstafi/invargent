import JCA.Designated.Escape

namespace JCA.Designated
open Pattern

variable {S B : Type} {rank : S → Nat} {n : Nat}
  (U T : Mask n) (R : Read n B)

def input : Var n B → Prop := Sum.elim (retained U T) (fun _ => True)

/-- This closure condition permits direct access to every retained
    input that an allowed existential carrier could have observed. -/
def Closed := ∀ i, T i → ∀ e, ¬ U e → R i (.inl e) →
  ∀ y, input U T y → (leading U).sees (.inl e) y → R i y

variable [DecidablePred T]

def direct : Information (Var n B) where
  source := input U T
  sees
    | .inl i, x => if T i then R i x else (leading U).sees (.inl i) x
    | .inr _, _ => False

def original [DecidablePred U] (base : Tree rank) (V : Var n B → Pattern rank (Var n B)) :
    Var n B → Pattern rank (Var n B)
  | .inl i => if U i then hole (.inl i) else if T i then lift base else V (.inl i)
  | .inr b => hole (.inr b)

variable {U T R} {E : Matrix rank n B}

omit [DecidablePred T] in
theorem input_source {x : Var n B} (s : input U T x) : (leading U).source x := by
  cases x with
  | inl => exact s.1
  | inr => trivial

theorem direct_with (A : Alphabet rank) {V}
    (ok : (direct U T R).Strategy V) (wins : Unifies E V) : With U T R E (fun i => V (.inl i)) := by
  classical
  let G := original U T A.base V
  let w := fun i => V (.inl i)
  have unchanged (x) (s : input U T x) : G x = hole x := by
    cases x with
    | inl i =>
      unfold G
      rw [original,if_pos s.1]
    | inr => rfl
  refine (with_iff U T R E A w).mpr ⟨G,?_,⟨?_,?_⟩,?_⟩
  · intro i hi x occ
    have h := (ok.2 (.inl i) (fun s => s.2 hi) x occ).2
    change (if T i then R i x else _) at h
    rwa [if_pos hi] at h
  · rintro (i|b) hi
    · unfold G; rw [original,if_pos (show U i from hi)]
    · rfl
  · rintro (i|b) hi x occ
    · change ¬ U i at hi
      unfold G at occ
      rw [original,if_neg hi] at occ
      split at occ
      · exact (no_lift _ _ occ).elim
      · rename_i kept
        obtain ⟨source,seen⟩ := ok.2 (.inl i) (fun h => hi h.1) _ occ
        change (if T i then R i x else _) at seen
        rw [if_neg kept] at seen
        exact ⟨input_source source,seen⟩
    · exact (hi trivial).elim
  · have eq : values T w G = V := by
      funext x
      cases x with
      | inr b => exact (ok.1 (.inr b) trivial).symm
      | inl i =>
        rw [values,replace]
        split
        · rename_i hi
          refine (congr_sub _ ?_).trans (sub_id _)
          exact fun y occ => unchanged y (ok.2 (.inl i) (fun h => h.2 hi) y occ).1
        · rename_i kept
          rw [sub]
          unfold G
          rw [original]
          split
          · rename_i s
            exact (ok.1 (.inl i) ⟨s,kept⟩).symm
          · rfl
    rw [eq]
    exact wins

theorem direct_sufficient (A : Alphabet rank) {V}
    (ok : (direct U T R).Strategy V) (wins : Unifies E V) : Leading U T R E :=
  ⟨_,direct_with A ok wins⟩

end JCA.Designated
