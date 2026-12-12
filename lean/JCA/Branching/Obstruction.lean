import JCA.Branching.Combine

namespace JCA.Branching.Obstruction
open Pattern Binary.Signature Counterexample Counterexample.Name

variable {S : Type} {r : S → Nat} (F : Frames arity r)

theorem binary_tree (s t : T) :
    F.tree (pair s t) = apply₂ (F.frame true) (F.tree s) (F.tree t) := by
  rw [pair,Frames.tree,apply₂]
  apply congr_eval
  intro z _
  rcases two z with l | h
  · subst z; rfl
  · subst z; rfl

theorem filled : F.tree b = fill (F.tree atom) (F.frame true) := by
  simp [b,binary_tree,apply₂,fill]

theorem wide_root (keep : F.Keeps) {f : S} (other : ∀ s, s ≠ f → r s = 0) :
    ∃ ps, F.frame true = node f ps := by
  have active : Both (F.frame true) := ⟨keep _ _,keep _ _⟩
  cases eq : F.frame true with
  | hole z =>
    rw [eq] at active
    exact ((by decide : lo ≠ hi) (Eq.trans active.1 (Eq.symm active.2))).elim
  | node s args =>
    by_cases same : s = f
    · subst s; exact ⟨_,rfl⟩
    rw [eq] at active
    obtain ⟨i,_⟩ := active.1
    have := i.isLt
    have := other s same
    omega

/-- Either the code of f(a,a) exposes three copies of the code of a,
    or the two larger values can be combined with one literal leaf.
    Neither case needs the translation to map a to a constant. -/
theorem encoded_answer (keep : F.Keeps) {a : Tree r} (unique : Sole a) {f : S}
    (wide : 3 ≤ r f) (other : ∀ s, s ≠ f → r s = 0) :
    HasAnswer (fun i => F.translate (D i)) (fun i => F.translate (C i)) := by
  by_cases yes : Three (F.tree atom) (F.tree b)
  · exact answer F yes
  let A := F.tree atom
  let B := F.tree b
  let p := F.frame true
  have active : Both p := ⟨keep _ _,keep _ _⟩
  have no : ¬ Three A (fill A p) := by rw [← filled]; exact yes
  obtain ⟨m⟩ := Mix.exists_mix a A B A unique f other no
  have shape : ∃ q : Pattern r (Tree r × Tree r), ∀ θ, q.eval θ = B ↔
      m.left.eval θ = A ∧ m.right.eval θ = A ∧ θ (a,m.extra) = a := by
    obtain ⟨ps,eq⟩ := wide_root F keep other
    have pp : p = node f ps := eq
    have eb : B = fill A (node f ps) := (filled F).trans (congrArg (fill A) eq)
    obtain ⟨q,hq⟩ := spare wide unique A (ps := ps) (pp ▸ active) m.left m.right (a,m.extra)
    rw [← eb] at hq
    exact ⟨q,hq⟩
  obtain ⟨q,hq⟩ := shape
  let tuple : Name → Pattern r (Tree r × Tree r)
    | x => q
    | i => m.merged
    | j => m.left
    | k => m.right
  refine (answers_are_patterns false complete _ _).mpr ⟨_,tuple,?_⟩
  intro row
  cases row
  · constructor
    · exact ⟨_,⟨Prod.fst,fun _ => rfl⟩,(pre_pad F _).mpr
        ((hq Prod.fst).mpr ⟨m.initialL,m.initialR,rfl⟩)⟩
    · rintro g ⟨θ,eq⟩ test
      rw [pre_pad,eq x] at test
      obtain ⟨l,t,extra⟩ := (hq θ).mp test
      rw [post_pad,funext eq]
      exact ⟨m.force θ l t (fun _ => extra),l,t⟩
  · constructor
    · refine ⟨_,⟨Prod.snd,fun _ => rfl⟩,(pins_pad F _).mpr ?_⟩
      exact ⟨m.nextM.trans (filled F).symm,m.nextL.trans (binary_tree F atom b).symm,
        m.nextR.trans (binary_tree F b atom).symm⟩
    · intro _ _ _ _ h; cases h

theorem encoded_obstruction (keep : F.Keeps) {a : Tree r} (unique : Sole a) {f : S}
    (wide : 3 ≤ r f) (other : ∀ s, s ≠ f → r s = 0) :
    ¬ HasAnswer D₂ C₂ ∧ HasAnswer (fun i => F.translate (D₂ i)) (fun i => F.translate (C₂ i)) :=
  ⟨fun h => impossible ((packed_iff D C).mp h),
    (Frames.packed_iff keep D C).mpr (encoded_answer F keep unique wide other)⟩

end JCA.Branching.Obstruction

namespace JCA.Branching
open Binary.Signature

theorem two_row_boundary {r : Bool → Nat} (zero : r false = 0) (wide : 2 ≤ r true) :
    (∃ F : Frames arity r,
      ∀ D C : Bool → Constraint arity Counterexample.Name,
        (∀ i, (D i).length = 1 ∧ (C i).length = 1) →
        (HasAnswer (fun i => F.translate (D i)) (fun i => F.translate (C i)) → HasAnswer D C)) ↔
      r true = 2 := by
  let P : Padding r := ⟨false,true,zero,wide⟩
  constructor
  · rintro ⟨F,reflect⟩
    have keep := keeps_of_reflection F reflect
    have unique : Sole P.alphabet.base := by
      intro s eq args
      cases s
      · change Tree.node P.a args = Tree.node P.a _
        congr 1; funext i; exact (P.zeroElim i).elim
      · omega
    have other (s : Bool) (ne : s ≠ true) : r s = 0 := by
      cases s
      · exact zero
      · exact (ne rfl).elim
    apply Classical.byContradiction
    intro ne
    have bad := Obstruction.encoded_obstruction F keep unique (by omega : 3 ≤ r true) other
    exact bad.1 (reflect _ _ (fun _ => ⟨rfl,rfl⟩) bad.2)
  · exact fun eq => ⟨P.pad,fun D C _ => (P.extension eq D C).mp⟩

/-- Any homomorphic interpretation from {a/0,f/2} to {a/0,F/k}
    that preserves and reflects answer existence on *all* instances
    requires k = 2. Both constructor contexts can be chosen arbitrarily. -/
theorem interpretation_boundary {r : Bool → Nat} (zero : r false = 0) (wide : 2 ≤ r true) :
    (∃ F : Frames arity r,
      ∀ {I V : Type} (D C : I → Constraint arity V),
        (HasAnswer (fun i => F.translate (D i)) (fun i => F.translate (C i)) ↔ HasAnswer D C)) ↔
      r true = 2 := by
  constructor
  · rintro ⟨F,reflect⟩
    exact (two_row_boundary zero wide).mp ⟨F,fun D C _ => (reflect D C).mp⟩
  · intro eq
    let P : Padding r := ⟨false,true,zero,wide⟩
    exact ⟨P.pad,fun D C => P.extension eq D C⟩

end JCA.Branching
