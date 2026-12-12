import JCA.RationalReplay

namespace JCA.RationalCode
open RationalReplay
variable {S T : Type} {a : S → Nat} {b : T → Nat}

/-- A translation can replace a whole subtree by a rational tree, or
    emit one constructor and recur on selected children. -/
abbrev Output (b : T → Nat) (I : Type) :=
  Rational.Tree b ⊕ (Σ g, Fin (b g) → I)

abbrev Rule (a : S → Nat) (b : T → Nat) :=
  (f : S) → (Fin (a f) → Rational.Tree a) → Output b (Fin (a f))

namespace Rule
variable (r : Rule a b)

def act (f : S) (args : Fin (a f) → Rational.Tree a) : Output b (Rational.Tree a) :=
  match r f args with
  | .inl t => .inl t
  | .inr ⟨g,j⟩ => .inr ⟨g,args ∘ j⟩

noncomputable def step (t : Rational.Tree a) : Output b (Rational.Tree a) :=
  act r (Rational.Tree.cases t).choose (Rational.Tree.cases t).choose_spec.choose

theorem step_node (f : S) (args : Fin (a f) → Rational.Tree a) :
    step r (Rational.Tree.node f args) = act r f args := by
  have unique {g ys} (h : Rational.Tree.node f args = Rational.Tree.node g ys) :
      act r g ys = act r f args := by
    obtain rfl := (Rational.Tree.node.inj h).1
    rw [eq_of_heq (Rational.Tree.node.inj h).2]
  exact unique (Rational.Tree.cases (Rational.Tree.node f args)).choose_spec.choose_spec

noncomputable def view (t : Rational.Tree a) : Rational.View T
  | [] =>
    match step r t with
    | .inl u => u.val []
    | .inr p => some p.1
  | i :: path =>
    match step r t with
    | .inl u => u.val (i :: path)
    | .inr p => if h : i < b p.1 then view (p.2 ⟨i,h⟩) path else none

theorem unfold_view (t : Rational.Tree a) :
    view r t = match step r t with
      | .inl u => u.val
      | .inr ⟨g,cs⟩ => Rational.layer g (fun i => view r (cs i)) := by
  funext path
  cases path <;> rw [view] <;> cases step r t with
  | inl => rfl
  | inr p => cases p; rfl

/-- Only the source descendants and the replacements chosen at those
    descendants can contribute states. -/
theorem regular (t : Rational.Tree a) : Rational.Regular b (view r t) := by
  let replacements := t.descendants.filterMap fun s => (step r s).getLeft?
  obtain ⟨terms,ok⟩ := Classical.skolem.mp fun u : Rational.Tree b => u.property
  let inherited := replacements.flatMap terms
  have cl := Rational.combine replacements terms (fun u => (ok u).2)
  let xs := t.descendants.map (view r) ++ inherited
  have mem {u} (m : u ∈ t.descendants) : view r u ∈ xs :=
    List.mem_append_left _ (List.mem_map.mpr ⟨u,m,rfl⟩)
  have sub (u) (m : u ∈ inherited) :
      ∃ g args, u = Rational.layer (rank := b) g args ∧ ∀ j, args j ∈ xs := by
    obtain ⟨g,bs,e,h⟩ := cl _ m
    exact ⟨g,bs,e,fun i => List.mem_append_right _ (h i)⟩
  refine ⟨xs,mem t.mem_descendants,?_⟩
  intro u hu
  rcases List.mem_append.mp hu with here | other
  · obtain ⟨v,m,rfl⟩ := List.mem_map.mp here
    obtain ⟨f,args,rfl⟩ := Rational.Tree.cases v
    rw [unfold_view,step_node,act]
    cases h : r f args with
    | inl w =>
      have wmem : w ∈ replacements :=
        List.mem_filterMap.mpr ⟨_,m,by simp only [step_node,act,h]; rfl⟩
      exact sub _ (List.mem_flatMap.mpr ⟨_,wmem,(ok w).1⟩)
    | inr p =>
      obtain ⟨g,j⟩ := p
      exact ⟨g,_,rfl,fun i => mem (Rational.Tree.descendants_child m (j i))⟩
  · exact sub _ other

noncomputable def map (t : Rational.Tree a) : Rational.Tree b := ⟨_,regular r t⟩

theorem map_node (f : S) (args : Fin (a f) → Rational.Tree a) :
    map r (Rational.Tree.node f args) = match r f args with
      | .inl u => u
      | .inr ⟨g,j⟩ => Rational.Tree.node g (fun i => map r (args (j i))) := by
  apply Subtype.ext
  change view r _ = _
  rw [unfold_view,step_node,act]
  cases r f args with
  | inl => rfl
  | inr p => cases p; rfl

/-- A common instruction on related children preserves generation.
    A replacement is the same tree on both sides of the pair. -/
theorem generated {Q : Type} {l u : Q → Rational.Tree a}
    (same : ∀ f xs ys, (∀ i, Generated l u (xs i) (ys i)) → r f xs = r f ys)
    {x y : Rational.Tree a} (h : Generated l u x y) :
    Generated (map r ∘ l) (map r ∘ u) (map r x) (map r y) := by
  let R := fun s t => s = t ∨ ∃ v w, Generated l u v w ∧ s = map r v ∧ t = map r w
  have equal (s : Rational.Tree b) :
      ∃ f xs ys, s = Rational.Tree.node f xs ∧ s = Rational.Tree.node f ys ∧
        ∀ i, R (xs i) (ys i) := by
    obtain ⟨g,args,rfl⟩ := Rational.Tree.cases s
    exact ⟨g,args,args,rfl,rfl,fun _ => Or.inl rfl⟩
  refine ⟨R,Or.inr ⟨_,_,h,rfl,rfl⟩,?_⟩
  rintro s t (rfl | ⟨v,w,gen,rfl,rfl⟩)
  · exact Or.inr (equal _)
  rcases gen.cases with ⟨q,rfl,rfl⟩ | ⟨f,xs,ys,rfl,rfl,next⟩
  · exact Or.inl ⟨q,rfl,rfl⟩
  rw [map_node,map_node,same f xs ys next]
  cases r f ys with
  | inl z => exact Or.inr (equal z)
  | inr p =>
    obtain ⟨g,j⟩ := p
    exact Or.inr ⟨g,_,_,rfl,rfl,fun i => Or.inr ⟨_,_,next (j i),rfl,rfl⟩⟩

end Rule
end JCA.RationalCode
