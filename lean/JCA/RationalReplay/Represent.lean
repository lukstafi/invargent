import JCA.RationalReplay.Forward

namespace JCA.RationalReplay
variable {S Q X I : Type} {rank : S → Nat} {qs : List Q} {xs : List X}
  {l r : Q → Rational.Tree rank} {v w : X → Rational.Tree rank}

noncomputable def samples (xs : List X) (v : X → Rational.Tree rank) :=
  xs.flatMap fun x => (v x).descendants

theorem sample_mem (allX : ∀ x, x ∈ xs) (v : X → Rational.Tree rank) (x : X) :
    v x ∈ samples xs v :=
  List.mem_flatMap.mpr ⟨x,allX x,Rational.Tree.mem_descendants _⟩

theorem sample_child {f : S} {args : Fin (rank f) → Rational.Tree rank}
    (m : Rational.Tree.node f args ∈ samples xs v) (i : Fin (rank f)) :
    args i ∈ samples xs v := by
  obtain ⟨x,hx,h⟩ := List.mem_flatMap.mp m
  exact List.mem_flatMap.mpr ⟨x,hx,Rational.Tree.descendants_child h i⟩

/-- The product of the two finite descendant sets bounds every path
    of the derivation. We can restrict the relation to this product. -/
theorem finite_pairs (allX : ∀ x, x ∈ xs)
    (gen : ∀ x, Generated l r (v x) (w x)) :
    ∃ pairs : List (Rational.Tree rank × Rational.Tree rank),
      (∀ x, (v x,w x) ∈ pairs) ∧ ∀ a b, (a,b) ∈ pairs →
        (∃ q, a = l q ∧ b = r q) ∨ ∃ f as bs,
          a = Rational.Tree.node f as ∧ b = Rational.Tree.node f bs ∧
            ∀ j, (as j,bs j) ∈ pairs := by
  classical
  let product := (samples xs v).flatMap fun a => (samples xs w).map (Prod.mk a)
  let pairs := product.filter fun p => decide (Generated l r p.1 p.2)
  have mem (a b) : (a,b) ∈ pairs ↔
      (a ∈ samples xs v ∧ b ∈ samples xs w) ∧ Generated l r a b := by
    simp [pairs,product]
  refine ⟨pairs,fun x => (mem _ _).mpr
    ⟨⟨sample_mem allX _ x,sample_mem allX _ x⟩,gen x⟩,?_⟩
  intro a b h
  obtain ⟨⟨ma,mb⟩,h⟩ := (mem _ _).mp h
  rcases h.cases with slot | ⟨f,as,bs,rfl,rfl,next⟩
  · exact Or.inl slot
  · exact Or.inr ⟨f,as,bs,rfl,rfl,fun j =>
      (mem _ _).mpr ⟨⟨sample_child ma j,sample_child mb j⟩,next j⟩⟩

private def value (u : Q → Rational.Tree rank) (z : I → Rational.Tree rank) :
    Q ⊕ (Σ f, Fin (rank f) → I) → Rational.Tree rank
  | .inl q => u q
  | .inr ⟨f,args⟩ => Rational.Tree.node f (fun j => z (args j))

/-- A finite presentation realizes the observations simultaneously.
    Slot roots always read their own parameters, even if two slot
    values happen to coincide. -/
theorem represent_generated (allQ : ∀ q, q ∈ qs) (allX : ∀ x, x ∈ xs)
    (gen : ∀ x, Generated l r (v x) (w x)) :
    ∃ (I : Type) (P : Rational.Presentation rank (Q ⊕ X) Q I),
      (∀ q, P.nodes (P.root (.inl q)) = .inl q) ∧
      (∃ z, Rational.Step P l z ∧ read P z = v) ∧
      (∃ z, Rational.Step P r z ∧ read P z = w) := by
  obtain ⟨pairs,roots,step⟩ := finite_pairs allX gen
  let V := {p // p ∈ pairs}
  let I := Q ⊕ V
  let a : I → Rational.Tree rank := Sum.elim l fun p => p.val.1
  let b : I → Rational.Tree rank := Sum.elim r fun p => p.val.2
  have instr (p : V) : ∃ d, p.val.1 = value l a d ∧ p.val.2 = value r b d := by
    obtain ⟨⟨x,y⟩,m⟩ := p
    rcases step x y m with ⟨q,h,k⟩ | ⟨f,as,bs,rfl,rfl,next⟩
    · exact ⟨.inl q,h,k⟩
    · exact ⟨.inr ⟨f,fun j => .inr ⟨_,next j⟩⟩,rfl,rfl⟩
  obtain ⟨d,hd⟩ := Classical.skolem.mp instr
  let P : Rational.Presentation rank (Q ⊕ X) Q I := {
    nodes := Sum.elim Sum.inl d
    root := Sum.elim Sum.inl (fun x => .inr ⟨_,roots x⟩)
    states := roster qs pairs.attach
    cover := cover allQ (List.mem_attach _)
  }
  refine ⟨I,P,fun _ => rfl,⟨a,?_,rfl⟩,⟨b,?_,rfl⟩⟩
  · rintro (q | p)
    · rfl
    · exact (hd p).1
  · rintro (q | p)
    · rfl
    · exact (hd p).2

end JCA.RationalReplay
