import JCA.Thesis.Flat

namespace JCA.Thesis.Flat

variable {S K X : Type} {F : Signature S K} {Y V : S → Type} {L : Language S}
  (d : Flat F) (q : Prefix X Y)

def schedule (s : S) : Schedule (d.Names X Y s) where
  input := Sum.elim (q.side s).input (fun p => q.types.input p.1)
  time := Sum.elim (q.side s).time (fun p => q.types.time p.1)

theorem before_pack {a b : Row F V X Y} {n : Nat} (h : q.Before a b n) (s : S) :
    (d.schedule q s).Before (d.pack a s) (d.pack b s) n := by
  rintro (y | ⟨x,j⟩) hu lt
  · exact h.2 s y hu lt
  · exact congrArg (fun t => d.extract t j) (h.1 x hu lt)

theorem before_unpack {a b : Family (d.Names X Y) V} {n : Nat}
    (h : ∀ s, (d.schedule q s).Before (a s) (b s) n) :
    q.Before (d.unpack a) (d.unpack b) n := by
  constructor
  · intro x hu lt
    exact congrArg d.make (funext fun j => h _ (.inr (x,⟨j,rfl⟩)) hu lt)
  · exact fun s y hu lt => h s (.inl y) hu lt

variable [DecidableEq S] (M : Model L V) (D C : Formula F L X Y)

def focus (init : ∀ s, V s) (s : S) (a : d.Names X Y s → V s) : Family (d.Names X Y) V :=
  fun t => if h : s = t then h ▸ a else fun _ => init t

theorem project (init : ∀ s, V s) (win : q.Wins (D.Holds M)) (s : S) :
    (d.schedule q s).Wins ((d.purePart D s).Holds M) := by
  obtain ⟨f,l,ok⟩ := win
  let tape (a : d.Names X Y s → V s) := d.unpack (d.focus init s a)
  have same (a : d.Names X Y s → V s) : d.pack (tape a) s = a := by
    simp [tape,focus]
  have earlier {a b : d.Names X Y s → V s} {n}
      (h : (d.schedule q s).Before a b n) : q.Before (tape a) (tape b) n := by
    apply d.before_unpack
    intro t
    by_cases e : s = t
    · subst t; simpa [focus]
    · intro i _ _; simp [focus,e]
  let play (a : d.Names X Y s → V s) := d.pack (f (tape a)) s
  refine ⟨play,⟨?_,?_⟩,fun a => (d.holds_pack M _ D).mpr (ok (tape a)) s⟩
  · intro a i input
    conv => rhs; rw [← same a]
    rcases i with y | ⟨x,j⟩
    · exact l.sideInput _ _ y input
    · exact congrArg (fun t => d.extract t j) (l.typeInput _ x input)
  · rintro a b (y | ⟨x,j⟩) output before
    · exact l.sideCausal _ _ _ y output (earlier before)
    · exact congrArg (fun t => d.extract t j) (l.typeCausal _ _ x output (earlier before))

theorem interleave (win : ∀ s, (d.schedule q s).Wins ((d.purePart D s).Holds M)) :
    q.Wins (D.Holds M) := by
  let play (a : Row F V X Y) := d.unpack (fun s => (win s).choose (d.pack a s))
  have l s := (win s).choose_spec.1
  refine ⟨play,⟨?_,?_,?_,?_⟩,fun a => (d.holds_unpack M _ D).mp
    (fun s => (win s).choose_spec.2 _)⟩
  · intro a x hx
    apply d.ext
    intro j
    exact (l _).copy (d.pack a _) (.inr (x,⟨j,rfl⟩)) hx
  · intro a s y hy; exact (l s).copy (d.pack a _) (.inl y) hy
  · intro a b x hx h
    apply d.ext
    intro j
    exact (l _).causal _ _ (.inr (x,⟨j,rfl⟩)) hx (d.before_pack q h _)
  · intro a b s y hy h; exact (l s).causal _ _ (.inl y) hy (d.before_pack q h s)

theorem game (init : ∀ s, V s) :
    q.Wins (D.Holds M) ↔ ∀ s, (d.schedule q s).Wins ((d.purePart D s).Holds M) :=
  ⟨d.project q M D init,d.interleave q M D⟩

theorem branch :
    Live (D.Holds M) (C.Holds M) ↔
      ∀ s, Live ((d.purePart D s).Holds M) ((d.purePart C s).Holds M) := by
  rw [← live_product]
  constructor
  · rintro ⟨⟨r,hr⟩,rel⟩
    exact ⟨⟨d.pack r,(d.holds_pack M r D).mpr hr⟩,
      fun z h => (d.holds_unpack M z C).mpr (rel _ ((d.holds_unpack M z D).mp h))⟩
  · rintro ⟨⟨z,hz⟩,rel⟩
    exact ⟨⟨d.unpack z,(d.holds_unpack M z D).mp hz⟩,
      fun r h => (d.holds_pack M r C).mp (rel _ ((d.holds_pack M r D).mpr h))⟩

end JCA.Thesis.Flat
