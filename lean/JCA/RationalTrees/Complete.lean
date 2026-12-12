import JCA.RationalTrees.Images
import JCA.RationalTrees.Propagation

namespace JCA.RationalTrees
open RationalReplay

variable {X Q : Type} {m : Monitor X} {s : Trace X} {l r : Q → T X}
    {n : Nat} {a u t : Shape} {v w : X → T X}

def FiniteTrace (l r : Q → T X) (s : Trace X) :=
  ∀ j, GeneratedF l r (s.stamp j) (s.stamp j) ∧
    GeneratedF l r (s.exit j) (s.exit j) ∧
    GeneratedF l r (s.tail j) (s.tail j) ∧
    GeneratedF l r (s.mid j) (s.mid j)

def Builds (m : Monitor X) (n : Nat) (a t : Shape) (s : Trace X) :=
  ∀ {Q : Type} (l r : Q → T X), Handles l r m s →
    (∀ i j, up i j →
      Image l r m.flip (entry m false i n (paint m false i a) (s.tail i)) (s.mid j)) ∧
    (∀ i j, down i j → Image l r m.flip (s.tail i) (s.mid j)) ∧
    (∀ j, bridge j → Image l r m.flip t.plain (s.exit j)) ∧
    FiniteTrace l r s

theorem diagonal_entry (m : Monitor X) (b i n a) {x : T X} (h : GeneratedF l r x x) :
    GeneratedF l r (entry m b i n (paint m b i a) x) (entry m b i n (paint m b i a) x) :=
  Image.cons (b := false) (Image.nullary rfl) (diagonal_time m b i n)
    (diagonal_paint m b i a) h

/-- Terminal step. The last intermediate list has one cell. The
    corresponding tail on the initial side is already empty. -/
def finish (m : Monitor X) (n : Nat) (t : Shape) : Trace X where
  tail _ := nil
  mid j := entry m true j (n+1) (paint m true j t) nil
  exit j := paint m true j t
  stamp j := time m true j (n+1)

theorem finish_builds (m : Monitor X) (n : Nat) (t : Shape) :
    Builds m n t t (finish m n t) := by
  intro Q l r ports
  refine ⟨?_,?_,?_,?_⟩
  · intro i j h
    exact Image.cons (ports.tags (.inl h)) (ports.forward_time h n)
      (ports.recolour (.inl h) t) (Image.nullary rfl)
  · exact fun _ j _ => ports (.stop j)
  · exact fun _ h => ports.cross h t
  · intro j
    have empty : GeneratedF l r nil nil := Image.nullary (b := false) rfl
    exact ⟨diagonal_time m true j (n+1),diagonal_paint m true j t,
      empty,diagonal_entry m true j (n+1) t empty⟩

def prepend (m : Monitor X) (n : Nat) (u : Shape) (s : Trace X) : Trace X where
  tail i := entry m false i (n+1) (paint m false i u) (s.tail i)
  mid j := entry m true j (n+1) (paint m true j u) (s.mid j)
  exit := s.exit
  stamp := s.stamp

theorem prepend_builds (change : Shape.Grow a u) (build : Builds m (n+1) u t s) :
    Builds m n a t (prepend m n u s) := by
  intro Q l r ports
  obtain ⟨forward,backward,cross,finite⟩ := build l r (ports.update rfl rfl)
  refine ⟨?_,?_,cross,?_⟩
  · intro i j h
    exact Image.cons (ports.tags (.inl h)) (ports.forward_time h n)
      (ports.grow h change) (forward _ _ h)
  · intro i j h
    exact Image.cons (ports.tags (.inr h)) (ports.backward_time h (n+1))
      (ports.recolour (.inr h) u) (backward _ _ h)
  · intro j
    obtain ⟨a,b,c,d⟩ := finite j
    exact ⟨a,b,diagonal_entry m false j (n+1) u c,diagonal_entry m true j (n+1) u d⟩

theorem path_builds (m : Monitor X) (n : Nat) (path : Shape.Path a t) :
    ∃ s, Builds m n a t s := by
  induction path generalizing n with
  | done => exact ⟨_,finish_builds m n _⟩
  | step growth _ ih =>
    obtain ⟨_,ready⟩ := ih (n+1)
    exact ⟨_,prepend_builds growth ready⟩

theorem individual (m : Monitor X) (h : Old (watch v w m)) :
    ∃ s, ∀ {Q : Type} (l r : Q → T X), Handles l r m s →
      Check (GeneratedF l r) m (watch v w m) s ∧ FiniteTrace l r s := by
  obtain ⟨t,eq⟩ := has_shape h
  obtain ⟨s,proof⟩ := path_builds m 0 (Shape.grow t)
  refine ⟨s,?_⟩
  intro Q l r ports
  obtain ⟨fwd,back,cross,finite⟩ := proof l r ports
  rw [← eq]
  exact ⟨⟨fwd,back,cross⟩,finite⟩

/-- Arbitrary finite watched observations have finite compatible
    traces. Each trace may choose a different path and length. -/
theorem complete (h : ∀ x, Old (v x) ∧ Old (w x)) : ∃ tr, Witness v w tr := by
  have old (m : Monitor X) : Old (watch v w m) := by
    unfold watch
    split
    · exact (h _).2
    · exact (h _).1
  obtain ⟨tr,works⟩ := Classical.skolem.mp (fun m => individual m (old m))
  exact ⟨tr,fun {_} l r ports m => works m l r (ports.handles m)⟩

end JCA.RationalTrees
