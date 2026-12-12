import InvarGenT.Rational.Visible

namespace InvarGenT.Rational

/-- Preserve every exposed tag, every equality of exposed subtrees and
    bounded linear observations of their labels together with the numeric
    variables. The trees below the selected paths may still be very large. -/
structure Frame {S : Signature} {A B : Axis} (d b : Nat)
    (T : Roots S A B) (ps : Pairs A B) : Prop where
  tags : ∀ {x y}, (x,y) ∈ visible d T → x.tag = y.tag
  same : ∀ {x y z w}, (x,y) ∈ visible d T → (z,w) ∈ visible d T → (x = z ↔ y = w)
  tests : Parallel b (ps ++ labels (visible d T))

namespace Frame
variable {S : Signature} {A B : Axis} {d b k m : Nat} {T : Roots S A B} {ps : Pairs A B}

theorem empty (S : Signature) (A B : Axis) (d b : Nat) :
    Frame d b ([] : Roots S A B) [] :=
  ⟨by simp [visible],by simp [visible],Parallel.cast_agree A B b⟩

theorem weaken (h : Frame d b T ps) (depth : k ≤ d) (budget : m ≤ b) : Frame k m T ps :=
  ⟨fun q => h.tags (visible_mono depth q),
    fun p q => h.same (visible_mono depth p) (visible_mono depth q),
    h.tests.restrict budget (fun _ u =>
      List.mem_append.mpr ((List.mem_append.mp u).imp_right (labels_mono depth)))⟩

theorem symm (h : Frame d b T ps) : Frame d b (T.map Prod.swap) (ps.map Prod.swap) := by
  have inv {x y} (m : (x,y) ∈ visible d (T.map Prod.swap)) : (y,x) ∈ visible d T := by
    rw [visible_swap] at m
    obtain ⟨⟨_,_⟩,hit,eq⟩ := List.mem_map.mp m
    cases eq
    exact hit
  refine ⟨fun q => (h.tags (inv q)).symm,fun p q => (h.same (inv p) (inv q)).symm,?_⟩
  rw [visible_swap,labels_swap,← List.map_append]
  exact h.tests.symm

theorem add_number (h : Frame d (Linear.grow b) T ps) (x : A.V) :
    ∃ y : B.V, Frame d b T ((x,y) :: ps) := by
  obtain ⟨y,tests⟩ := h.tests.extend x
  exact ⟨y,h.tags,h.same,tests⟩

theorem lookup (h : Frame d b T ps) {x z : Tree S A} {y w : Tree S B}
    (m : (x,y) ∈ T) (n : (z,w) ∈ T) : x = z ↔ y = w :=
  h.same (root_visible d m) (root_visible d n)

theorem expose {x : Tree S A} {y : Tree S B}
    (m : (x,y) ∈ T) (zero : 1 ≤ d) {i : Nat} (hi : i < S.bound) :
    (x.child i,y.child i) ∈ visible d T :=
  visible_mono zero (child_visible (root_visible 0 m) hi)

end Frame

namespace Axis
variable (B : Axis)

private theorem outside (ys : List B.V) : ∃ u, u ∉ ys := by
  have bound (ns : List Int) : ∃ k : Int, ∀ i ∈ ns, i < k := by
    induction ns with
    | nil => exact ⟨0,by simp⟩
    | cons a ns ih =>
      obtain ⟨k,bound⟩ := ih
      refine ⟨max (a+1) k,?_⟩
      intro i m
      rcases List.mem_cons.mp m with rfl|m
      · omega
      · have := bound _ m; omega
  obtain ⟨k,h⟩ := bound (ys.map B.ceil)
  refine ⟨B.cast k,?_⟩
  intro m
  have less := h _ (List.mem_map.mpr ⟨_,m,rfl⟩)
  have ge : k ≤ B.ceil (B.cast k) := (B.cast_le _ _).mp ((B.ceil_le _ _).mpr (Int.le_refl _))
  omega

/-- Assign separate, unused numeric labels to a finite set of frontier
    trees. Equal source trees always receive the same label. -/
theorem fresh {X : Type} (xs : List X) (avoid : List B.V) :
    ∃ f : X → B.V, (∀ x ∈ xs, f x ∉ avoid) ∧
      ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y := by
  classical
  induction xs generalizing avoid with
  | nil => exact ⟨fun _ => B.cast 0,by simp,by simp⟩
  | cons x xs ih =>
    obtain ⟨u,miss⟩ := B.outside avoid
    obtain ⟨g,ok,inj⟩ := ih (u :: avoid)
    refine ⟨fun y => if y = x then u else g y,?_,?_⟩
    · intro y m
      dsimp only
      split
      · exact miss
      · rename_i ne
        exact fun hit => ok _ ((List.mem_cons.mp m).resolve_left ne) (.tail _ hit)
    · intro y my z mz eq
      dsimp only at eq
      split at eq <;> split at eq
      · exact (by subst y; subst z; rfl)
      · rename_i _ ne
        exact (ok _ ((List.mem_cons.mp mz).resolve_left ne) (by rw [← eq]; simp)).elim
      · rename_i ne _
        exact (ok _ ((List.mem_cons.mp my).resolve_left ne) (by rw [eq]; simp)).elim
      · rename_i ne neq
        exact inj _ ((List.mem_cons.mp my).resolve_left ne) _
          ((List.mem_cons.mp mz).resolve_left neq) eq

end Axis
end InvarGenT.Rational
