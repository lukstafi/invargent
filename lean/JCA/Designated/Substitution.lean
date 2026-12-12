import JCA.Designated.Swap

namespace JCA.Designated
open Pattern Certificate

variable {S : Type} {rank : S → Nat} {n : Nat} (U T : Mask n)
    (pub : Comparison n) (priv : Mask n) (E : System rank n)

def Allowed (σ : Bodies rank n) :=
  (∀ i, ¬ T i → σ i = hole i) ∧ ∀ i, T i → ∀ j, occurs j (σ i) → pub i j

variable [DecidablePred T]

def substOf (w : Witness rank n Empty) : Bodies rank n :=
  fun i => (replace T w (.inl i)).sub (fun x => hole (unwrap x))

theorem spec_sub (w : Witness rank n Empty) :
    specialized T (embed E) w = embed (E.map (Eqn.map (substOf T w))) := by
  have eq (i) : embedTerm (substOf T w i) = replace T w (.inl i) := by
    rw [embedTerm,substOf,sub_sub]
    refine (congr_sub _ ?_).trans (sub_id _)
    rintro (j|x) _
    · rfl
    · cases x
  have same (p : Term rank n) :
      (embedTerm p).sub (replace T w) = embedTerm (p.sub (substOf T w)) := by
    simp only [embedTerm,sub_sub,sub]
    exact congr_sub _ (fun i _ => (eq i).symm)
  simp only [specialized,embed,List.map_map]
  apply List.map_congr_left
  intro e _
  change Eqn.mk ((embedTerm e.lhs).sub _) ((embedTerm e.rhs).sub _) = _
  rw [same,same]; rfl

theorem allowed_of_permitted {w : Witness rank n Empty} (h : Permitted T (reads pub priv) w) :
    Allowed T pub (substOf T w) := by
  constructor
  · intro i hi
    rw [substOf,replace,if_neg hi]
    rfl
  · intro i hi j occ
    rw [substOf,replace,if_pos hi,occurs_sub] at occ
    obtain ⟨k|x,o,l⟩ := occ
    · cases (show j = k from l)
      exact h i hi (.inl _) o
    · cases x

theorem realize_allowed {σ : Bodies rank n} (h : Allowed T pub σ) :
    ∃ w : Witness rank n Empty, Permitted T (reads pub priv) w ∧ substOf T w = σ := by
  refine ⟨fun i => embedTerm (σ i),?_,?_⟩
  · rintro i hi (j|x) occ
    · exact h.2 _ hi j ((embed_occ ..).mp occ)
    · cases x
  · funext i
    rw [substOf,replace]
    split
    · rw [embedTerm,sub_sub]
      exact sub_id _
    · exact (h.1 i (by assumption)).symm

theorem substituted_iff (w : Witness rank n Empty) :
    Valid U (specialized T (embed E) w) ↔
      (originalGame U).Wins (E.map (Eqn.map (substOf T w))) := by
  rw [spec_sub,original_iff]

theorem by_substitution :
    Leading U T (reads pub priv) (embed E) ↔
      ∃ σ, Allowed T pub σ ∧ (originalGame U).Wins (E.map (Eqn.map σ)) := by
  constructor
  · rintro ⟨w,p,v⟩
    exact ⟨_,allowed_of_permitted _ _ _ p,(substituted_iff U T E w).mp v⟩
  · rintro ⟨σ,a,g⟩
    obtain ⟨w,p,eq⟩ := realize_allowed T pub priv a
    exact ⟨w,p,(substituted_iff U T E w).mpr (by rwa [eq])⟩

end JCA.Designated
