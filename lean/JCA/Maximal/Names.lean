import JCA.Maximal.Traverse
import JCA.Maximal.Normalize

namespace JCA.Maximal.Search
open Pattern

variable {S X Y : Type} {rank : S → Nat}
  [DecidableEq S] [DecidableEq Y]

attribute [local instance] Decision.termEq

/-- A fresh residual always takes the next unused label. A previously
    introduced label can be reused only at an identical target subtree. -/
def cut (p : Pattern rank Y) : Choices (Pattern rank Y) (Pattern rank Nat) :=
  fun xs =>
    (hole xs.length,xs ++ [p]) ::
      ((List.range xs.length).filter fun j => decide (xs[j]? = some p)).map fun j => (hole j,xs)

def Read (p : Pattern rank Y) (q : Pattern rank Nat) (xs : List (Pattern rank Y)) :=
  ∀ σ : Nat → Pattern rank Y, (∀ i t, xs[i]? = some t → σ i = t) → q.sub σ = p

omit [DecidableEq S] [DecidableEq Y] in
theorem read_more {p : Pattern rank Y} {q xs ys}
    (ext : xs <+: ys) (ok : Read p q xs) : Read p q ys := by
  obtain ⟨zs,rfl⟩ := ext
  intro σ binds
  apply ok σ
  intro i t h
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp h
  exact binds i t (by rw [List.getElem?_append_left lt,h])

theorem cut_sound {p : Pattern rank Y} {q xs ys} (m : (q,ys) ∈ cut p xs) :
    xs <+: ys ∧ Read p q ys := by
  rcases List.mem_cons.mp m with eq | mem
  · cases eq
    refine ⟨List.prefix_append ..,fun σ binds => binds xs.length p ?_⟩
    rw [List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]; rfl
  · obtain ⟨j,hit,eq⟩ := List.mem_map.mp mem
    cases eq
    have hj := of_decide_eq_true (List.mem_filter.mp hit).2
    exact ⟨List.prefix_refl _,fun _ binds => binds _ _ hj⟩

theorem cut_complete [DecidableEq X] (σ : X → Pattern rank Y) (x : X) (xs : List X) :
    ∃ ys, xs <+: ys ∧ Seen ys (hole (rank := rank) x) ∧
      (rename ys (hole x),ys.map σ) ∈ cut (σ x) (xs.map σ) := by
  by_cases h : x ∈ xs
  · refine ⟨xs,List.prefix_refl _,?_,List.mem_cons_of_mem _ ?_⟩
    · intro y eq
      cases (show y = x from eq); exact h
    · refine List.mem_map.mpr ⟨xs.idxOf x,List.mem_filter.mpr ⟨?_,?_⟩,rfl⟩
      · rw [List.mem_range,List.length_map]
        exact List.idxOf_lt_length h
      · rw [decide_eq_true_eq,List.getElem?_map,idx h]
        rfl
  · refine ⟨xs ++ [x],List.prefix_append ..,?_,List.mem_cons.mpr (.inl ?_)⟩
    · intro y eq
      cases (show y = x from eq); simp
    · simp [rename,sub,List.idxOf_append,h]

end JCA.Maximal.Search
