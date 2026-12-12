import JCA.Designated.Play

namespace JCA.Designated
open Pattern Certificate

variable {S : Type} {rank : S → Nat} {n : Nat} {η : Inputs rank n}
    (P : Plan η) {E : System rank n} {U K : Mask n} {mode : Rule}
    {order : Comparison n}

def sides (E : System rank n) := E.map Eqn.lhs ++ E.map Eqn.rhs

def Supports (E : System rank n) := ∀ t ∈ sides E, ∀ i, occurs i t → occurs i (P.project t)

theorem in_sides {e} (m : e ∈ E) : e.lhs ∈ sides E ∧ e.rhs ∈ sides E :=
  ⟨List.mem_append_left _ (List.mem_map.mpr ⟨_,m,rfl⟩),
    List.mem_append_right _ (List.mem_map.mpr ⟨_,m,rfl⟩)⟩

noncomputable def transform (e : Eqn rank (Var n Empty)) :=
  embedEq (projectEq P (e.map fun x => hole (unwrap x)))

@[simp] theorem transform_embed (e : Eqn rank (Fin n)) :
    transform P (embedEq e) = embedEq (projectEq P e) := by
  have id (p : Term rank n) : (embedTerm p).sub (fun x => hole (unwrap x)) = p := by
    rw [embedTerm,sub_sub]
    exact sub_id _
  have same : (embedEq e).map (fun x => hole (unwrap x)) = e := by
    change Eqn.mk ((embedTerm e.lhs).sub _) ((embedTerm e.rhs).sub _) = _
    rw [id,id]
  rw [transform,same]

theorem embed_hole (p : Term rank n) (i : Fin n) :
    embedTerm p = hole (.inl i) ↔ p = hole i := by
  cases p <;> simp [embedTerm,sub]

theorem project_rewrite (A : Alphabet rank) (active : Holds E η) (full : Supports P E) :
    Rewrite U (embed E) (transform P) := by
  have support (t : Term rank n) (m : t ∈ sides E) (i : Fin n) :
      occurs (.inl i) (embedTerm (P.project t)) ↔ occurs (.inl i) (embedTerm t) := by
    rw [embed_occ,embed_occ]
    exact ⟨P.scope t i,full t m i⟩
  constructor
  · intro a hit i
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp hit
    rw [transform_embed]
    change embedTerm e.lhs = _ → embedTerm (P.project e.lhs) = _
    simp only [embed_hole]
    intro h
    rw [h,P.hole]
  · intro a hit i
    obtain ⟨e,m,rfl⟩ := List.mem_map.mp hit
    rw [transform_embed]
    exact (support _ (in_sides m).2 i).mp
  · intro a hit i
    obtain ⟨e,m,rfl⟩ := List.mem_map.mp hit
    rw [transform_embed,uses_iff,uses_iff]
    exact or_congr (support _ (in_sides m).1 i) (support _ (in_sides m).2 i)
  · intro a hit v
    obtain ⟨e,m,rfl⟩ := List.mem_map.mp hit
    rw [transform_embed]
    have h : Holds [e] η := fun f mf => List.mem_singleton.mp mf ▸ active e m
    exact (original_iff U (project P [e])).mpr
      (project_wins P A h ((original_iff U [e]).mp v))

theorem project_escape (A : Alphabet rank) (active : Holds E η) (full : Supports P E)
    (esc : Escape U K order mode (embed E)) : Escape U K order mode (embed (project P E)) := by
  have heads : mode ≠ .weak → PublicHeads (embed E) := by
    intro ne e mem
    have solved : Solved (embed E) := by
      cases mode with
      | weak => exact (ne rfl).elim
      | strong => exact esc.1
      | both => exact esc.2.1
    obtain ⟨x,h⟩ := Option.isSome_iff_exists.mp (solved.2 e mem).1
    cases x with
    | inl i => exact ⟨i,(head_iff ..).mp h⟩
    | inr x => cases x
  have same : (embed E).map (transform P) = embed (project P E) := by
    simp only [embed,project,List.map_map,Function.comp_def,transform_embed]
  rw [← same]
  exact (project_rewrite P A active full).escape heads esc

end JCA.Designated
