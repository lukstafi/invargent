import JCA.FixedSamples.Blocks

namespace JCA.FixedSamples
open DAG Programs

variable {A V : Type} [DecidableEq A] [DecidableEq V]
    (xs : Roster A) (vs : Space V) (d h : A → A) (f : A → V)

def Together (p : A → A) (f : A → V) (v w : V) :=
  ∃ x y, p x = p y ∧ f x = v ∧ f y = w

theorem joined_point (a : A) (v : V) :
    Sum.inl v ∈ joined xs vs d h f a ↔ ∃ x, h x = a ∧ f x = v := by
  simp only [joined,mem_summary,xs.complete,true_and,within,decide_eq_true_eq,mem_used]
  constructor
  · rintro ⟨_,x,⟨hx,_⟩,vx⟩
    exact ⟨x,hx,vx⟩
  · rintro ⟨x,hx,vx⟩
    exact ⟨_,x,⟨hx,rfl⟩,vx⟩

theorem joined_pair (a : A) (v w : V) :
    Sum.inr (v,w) ∈ joined xs vs d h f a ↔
      ∃ x y, h x = a ∧ h y = a ∧ d x = d y ∧ f x = v ∧ f y = w := by
  simp only [joined,mem_summary,xs.complete,true_and,within,Bool.and_eq_true,
    decide_eq_true_eq,mem_used]
  constructor
  · rintro ⟨b,⟨x,⟨hx,dx⟩,vx⟩,y,⟨hy,dy⟩,wy⟩
    exact ⟨x,y,hx,hy,dx.trans dy.symm,vx,wy⟩
  · rintro ⟨x,y,hx,hy,same,vx,wy⟩
    exact ⟨_,⟨x,⟨hx,same⟩,vx⟩,y,⟨hy,rfl⟩,wy⟩

theorem recorded_left (sub : Refines d h) (v w : V) :
    Sum.inl (v,w) ∈ recorded xs vs d h f ↔ Together d f v w := by
  simp only [recorded,mem_summary,xs.complete,true_and,finish,has_iff,joined_pair]
  constructor
  · rintro ⟨_,x,y,_,_,same,vx,wy⟩
    exact ⟨x,y,same,vx,wy⟩
  · rintro ⟨x,y,same,vx,wy⟩
    exact ⟨_,x,y,sub _ _ same,rfl,same,vx,wy⟩

theorem recorded_right (v w : V) :
    Sum.inr (v,w) ∈ recorded xs vs d h f ↔ Together h f v w := by
  simp only [recorded,mem_summary,xs.complete,true_and,finish,Bool.and_eq_true,
    has_iff,joined_point]
  constructor
  · rintro ⟨a,⟨x,hx,vx⟩,y,hy,wy⟩
    exact ⟨x,y,hx.trans hy.symm,vx,wy⟩
  · rintro ⟨x,y,same,vx,wy⟩
    exact ⟨_,⟨x,same,vx⟩,y,rfl,wy⟩

def edges (vs : Space V) (side : Pair V → Endpoints V) (r : List (Endpoints V)) : Links V :=
  vs.pairs.list.filter fun p => has r (side p)

theorem in_edges (side : Pair V → Endpoints V) (r : List (Endpoints V)) (p : Pair V) :
    p ∈ edges vs side r ↔ side p ∈ r := by simp [edges,vs.pairs.complete]

omit [DecidableEq A] [DecidableEq V] in
theorem agrees_together {Y : Type} (p : A → A) (f : A → V) (E : Links V)
    (pair : ∀ v w, (v,w) ∈ E ↔ Together p f v w) (g : V → Y) :
    Agrees E g ↔ ConstantOn p (g ∘ f) := by
  constructor
  · exact fun ok x y eq => ok _ ((pair _ _).mpr ⟨x,y,eq,rfl,rfl⟩)
  · rintro ok ⟨v,w⟩ mem
    obtain ⟨x,y,eq,rfl,rfl⟩ := (pair v w).mp mem
    exact ok _ _ eq

end JCA.FixedSamples
