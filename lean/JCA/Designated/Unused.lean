import JCA.Designated.Compression

namespace JCA.Designated
open Pattern Maximal

variable {S B : Type} {rank : S → Nat} {n : Nat}
    (U T : Mask n) (R : Read n B) (E : Matrix rank n B)

def Visible : Var n B → Prop
  | .inl _ => True
  | .inr x => x ∈ privateNames E

def restricted : Read n B := fun i x => R i x ∧ Visible E x

variable [DecidableEq B]

instance visibleDecision (x : Var n B) : Decidable (Visible E x) :=
  match x with
  | .inl _ => isTrue trivial
  | .inr _ => inferInstanceAs (Decidable (_ ∈ privateNames E))

def omitUnused (base : Tree rank) (x : Var n B) :=
  if Visible E x then hole x else lift base

variable [DecidablePred T]

theorem restricted_iff (base : Tree rank) :
    Leading U T (restricted R E) E ↔ Leading U T R E := by
  constructor
  · exact monotone U T _ E (fun _ _ _ h => h.1)
  · rintro ⟨w,h,v⟩
    refine ⟨fun i => (w i).sub (omitUnused E base),?_,?_⟩
    · intro i hi x occ
      obtain ⟨y,oy,ox⟩ := (occurs_sub ..).mp occ
      unfold omitUnused at ox
      split at ox
      · rename_i vis
        cases (show x = y from ox)
        exact ⟨h i hi x oy,vis⟩
      · exact (no_lift _ _ ox).elim
    · intro b
      let β := fun x => if x ∈ privateNames E then b x else base
      obtain ⟨play,legal,win⟩ := v β
      refine ⟨play,legal,?_⟩
      intro t
      rw [valid_holds]
      apply holds_congr ((valid_holds ..).mp (win t))
      rintro (i|x) mem
      · simp only [replace]
        split
        · rw [eval_sub]
          apply congr_eval
          rintro (j|x) _
          · simp [omitUnused,Visible,eval]
          · by_cases used : x ∈ privateNames E <;>
              simp [omitUnused,Visible,eval,β,used]
        · rfl
      · exact if_pos (private_used mem)

omit [DecidableEq B] in
theorem all_visible (x : Var n B) (v : Visible E x) :
    x ∈ Designated.variables n (privateNames E) := by
  cases x with
  | inl i => exact List.mem_append_left _ (List.mem_map.mpr ⟨_,Certificate.mem_names i,rfl⟩)
  | inr x => exact List.mem_append_right _ (List.mem_map.mpr ⟨x,v,rfl⟩)

end JCA.Designated
