import JCA.Designated.Delete

namespace JCA.Designated
open Pattern

variable {S B : Type} {rank : S → Nat} {n : Nat}

theorem head_iff {X : Type} (e : Eqn rank X) (x : X) :
    head? e = some x ↔ e.lhs = hole x := by
  rw [head?]
  cases e.lhs <;> simp

/-- Data needed to transport either escape convention to a presentation
    over a different type of private names. -/
structure Rewrite {Y : Type} (U : Mask n) (E : Matrix rank n B)
    (f : Eqn rank (Var n B) → Eqn rank (Var n Y)) : Prop where
  head : ∀ e ∈ E, ∀ i, e.lhs = hole (.inl i) → (f e).lhs = hole (.inl i)
  right : ∀ e ∈ E, ∀ i, occurs (.inl i) (f e).rhs → occurs (.inl i) e.rhs
  uses : ∀ e ∈ E, ∀ i, Uses (f e) i ↔ Uses e i
  valid : ∀ e ∈ E, Valid U [e] → Valid U [f e]

variable {Y : Type} {U K : Mask n} {order : Comparison n} {mode : Rule}
    {E : Matrix rank n B} {f : Eqn rank (Var n B) → Eqn rank (Var n Y)}

def PublicHeads (E : Matrix rank n B) := ∀ e ∈ E, ∃ i, e.lhs = hole (.inl i)

theorem Rewrite.weak (r : Rewrite U E f) (h : Weak U K order E) :
    Weak U K order (E.map f) := by
  intro a hit
  obtain ⟨e,m,rfl⟩ := List.mem_map.mp hit
  rcases h e m with s | v
  · exact .inl (by simp only [Scoped,r.uses e m]; exact s)
  · exact .inr (r.valid e m v)

theorem Rewrite.strong (r : Rewrite U E f) (heads : PublicHeads E)
    (h : Strong U K order E) : Strong U K order (E.map f) := by
  have eq (e) (m : e ∈ E) : ∃ i, head? e = some (.inl i) ∧ head? (f e) = some (.inl i) := by
    obtain ⟨i,he⟩ := heads e m
    exact ⟨i,(head_iff ..).mpr he,(head_iff ..).mpr (r.head e m i he)⟩
  have restore (e) (m : e ∈ E) (i) (a : head? (f e) = some (.inl i)) :
      head? e = some (.inl i) := by
    obtain ⟨_,l,b⟩ := eq e m
    cases Sum.inl.inj (Option.some.inj (b.symm.trans a))
    exact l
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [List.map_map]
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (List.pairwise_map.mp h.1.1)
    intro e a m ma ne same
    obtain ⟨i,l,b⟩ := eq e m
    exact ne (l.trans (restore a ma i (Eq.trans (Eq.symm same) b)).symm)
  · intro a hit
    obtain ⟨e,m,rfl⟩ := List.mem_map.mp hit
    obtain ⟨i,_,b⟩ := eq e m
    refine ⟨by rw [b]; rfl,?_⟩
    rintro (j|x) occ hit
    · obtain ⟨a,ma,he⟩ := List.mem_map.mp hit
      obtain ⟨g,mg,rfl⟩ := List.mem_map.mp ma
      exact (h.1.2 e m).2 _ ((mem_vars ..).mpr (r.right e m j ((mem_vars ..).mp occ)))
        (List.mem_map.mpr ⟨g,mg,restore g mg j he⟩)
    · obtain ⟨a,ma,he⟩ := List.mem_map.mp hit
      obtain ⟨g,mg,rfl⟩ := List.mem_map.mp ma
      obtain ⟨_,_,copy⟩ := eq g mg
      rw [copy] at he
      cases he
  · intro a hit
    obtain ⟨e,m,rfl⟩ := List.mem_map.mp hit
    exact fun k hk head u hu occ =>
      h.2 e m k hk (restore e m k head) u hu ((r.uses e m u).mp occ)

theorem Rewrite.escape (r : Rewrite U E f) (heads : mode ≠ .weak → PublicHeads E)
    (h : Escape U K order mode E) : Escape U K order mode (E.map f) := by
  cases mode with
  | weak => exact r.weak h
  | strong => exact r.strong (heads (by decide)) h
  | both => exact ⟨r.weak h.1,r.strong (heads (by decide)) h.2⟩

end JCA.Designated
