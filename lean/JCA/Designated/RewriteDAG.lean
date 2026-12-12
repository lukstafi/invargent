import JCA.Designated.Decompose

namespace JCA.Designated.DAG
open Pattern Certificate

variable {S : Type} {rank : S → Nat} {n : Nat}
    {U K : Mask n} {order : Comparison n} {mode : Rule}
    {E : System rank n} {f : Term rank n → Term rank n}

def Full (E : System rank n) (f : Term rank n → Term rank n) :=
  ∀ t ∈ sides E, ∀ i, occurs i t → occurs i (f t)

def lifted (f : Term rank n → Term rank n) (e : Eqn rank (Var n Empty)) :=
  embedEq (applyEq f (e.map fun x => hole (unwrap x)))

@[simp] theorem lifted_eq (f : Term rank n → Term rank n) (e : Eqn rank (Fin n)) :
    lifted f (embedEq e) = embedEq (applyEq f e) := by
  have id (p : Term rank n) : (embedTerm p).sub (fun x => hole (unwrap x)) = p := by
    rw [embedTerm,sub_sub]
    exact sub_id _
  have same : (embedEq e).map (fun x => hole (unwrap x)) = e := by
    change Eqn.mk ((embedTerm e.lhs).sub _) ((embedTerm e.rhs).sub _) = _
    rw [id,id]
  rw [lifted,same]

theorem same_uses (full : Full E f) (r : Restrict f) {e} (m : e ∈ E) (i) :
    Uses (embedEq (applyEq f e)) i ↔ Uses (embedEq e) i := by
  rw [uses_iff,uses_iff]
  have eq (t) (h : t ∈ sides E) :
      occurs (.inl i) (embedTerm (f t)) ↔ occurs (.inl i) (embedTerm t) := by
    rw [embed_occ,embed_occ]
    exact ⟨r.support t i,full t h i⟩
  exact or_congr (eq _ (in_sides m).1) (eq _ (in_sides m).2)

theorem strong_rewrite (A : Alphabet rank) (full : Full E f) (r : Restrict f)
    (h : Strong U K order (embed E)) : Strong U K order (embed (applyAll f E)) := by
  have transform : Rewrite U (embed E) (lifted f) := by
    constructor
    · intro a hit i
      obtain ⟨e,_,rfl⟩ := List.mem_map.mp hit
      rw [lifted_eq]
      change embedTerm e.lhs = _ → embedTerm (f e.lhs) = _
      simp only [embed_hole]
      intro eq
      rw [eq,r.hole]
    · intro a hit i
      obtain ⟨e,_,rfl⟩ := List.mem_map.mp hit
      rw [lifted_eq]
      exact fun o => (embed_occ ..).mpr (r.support _ _ ((embed_occ ..).mp o))
    · intro a hit i
      obtain ⟨e,m,rfl⟩ := List.mem_map.mp hit
      rw [lifted_eq]
      exact same_uses full r m i
    · intro a hit v
      obtain ⟨e,m,rfl⟩ := List.mem_map.mp hit
      rw [lifted_eq]
      obtain ⟨i,he⟩ := solved_lhs h.1 e m
      apply (original_iff U [applyEq f e]).mpr
      have w := (original_iff U [e]).mp v
      cases e with
      | mk l p =>
        change l = hole i at he
        subst l
        simp only [applyEq,r.hole]
        exact preserve_primitive A r _ _ w
  have heads : PublicHeads (embed E) := by
    intro a hit
    obtain ⟨e,m,rfl⟩ := List.mem_map.mp hit
    obtain ⟨i,l⟩ := solved_lhs h.1 e m
    exact ⟨i,(embed_hole ..).mpr l⟩
  have eq : (embed E).map (lifted f) = embed (applyAll f E) := by
    simp only [embed,applyAll,List.map_map,Function.comp_def,lifted_eq]
  rw [← eq]
  exact transform.strong heads h

theorem escape (A : Alphabet rank) (full : Full E f) (r : Restrict f)
    (norm : Normal U K order mode E) (esc : Escape U K order mode (embed E)) :
    Escape U K order mode (embed (applyAll f E)) := by
  have weak (use : mode ≠ .strong) : Weak U K order (embed (applyAll f E)) := by
    intro a hit
    obtain ⟨b,mb,rfl⟩ := List.mem_map.mp hit
    obtain ⟨e,m,rfl⟩ := List.mem_map.mp mb
    by_cases scope : Scoped U K order (embedEq e)
    · left
      simp only [Scoped,same_uses full r m]
      exact scope
    · exact .inr (primitive_valid A r e (norm use e m) scope)
  cases mode with
  | weak => exact weak (by decide)
  | strong => exact strong_rewrite A full r esc
  | both => exact ⟨weak (by decide),strong_rewrite A full r esc.2⟩

end JCA.Designated.DAG
