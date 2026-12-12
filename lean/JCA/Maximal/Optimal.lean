import JCA.Maximal.Words

namespace JCA.Maximal.Samples.Constants
open Bits

variable {X : Type} {m n k : Nat}

def rank (_ : Fin m) := 0
def atom (a : Fin m) : Tree (rank (m := m)) := .node a Fin.elim0
def root : Tree (rank (m := m)) → Fin m
  | .node a _ => a

theorem injective {t u : Tree (rank (m := m))} (h : root t = root u) : t = u := by
  cases t with
  | node a ps =>
    cases u with
    | node b qs =>
      cases (show a = b from h)
      exact congrArg (Tree.node _) (funext fun i => Fin.elim0 i)

variable [DecidableEq X] (Q : Tuple (rank (m := m)) n X) [Nonempty (Fin k)]

/-- Every test family gives one nonconstant column per visible name. -/
theorem lower (A : Alphabet (rank (m := m))) (tests : Fin k → X → Tree (rank (m := m)))
    (exact : Exact Q tests) : (support Q).length + m ≤ m ^ k := by
  classical
  have sep := necessary A exact
  let col := fun x i => root (tests i x)
  have nd : ((support Q).map col).Nodup := by
    apply List.pairwise_map.mpr
    have h : (support Q).Nodup := Decision.distinct_nodup _
    apply List.Pairwise.imp_of_mem _ h
    intro x y hx hy ne eq
    exact ne (sep.unique x y ((mem Q x).mp hx) ((mem Q y).mp hy)
      (fun i => injective (congrFun eq i)))
  have le : ((support Q).map col).length ≤ (available m k).length := by
    apply Thesis.Tuples.length_bound nd
    intro c h
    obtain ⟨x,v,rfl⟩ := List.mem_map.mp h
    apply (available_iff _).mpr
    intro a
    obtain ⟨i,avoid⟩ := sep.varies x ((mem Q x).mp v) a
    exact ⟨i,fun eq => avoid Fin.elim0 (injective (u := atom a) eq)⟩
  rw [List.length_map] at le
  rw [← capacity m k]
  exact Nat.add_le_add_right le _

def tests (d : Fin m) (k : Nat) (i : Fin k) (x : X) :=
  atom (((available m k)[(support Q).idxOf x]?).getD (fun _ => d) i)

theorem unique {T : Type} {xs : List T} (h : xs.Nodup)
    {i j : Nat} {hi : i < xs.length} {hj : j < xs.length} (eq : xs[i] = xs[j]) : i = j := by
  have ne := List.pairwise_iff_getElem.mp h
  have up : ¬ i < j := fun lt => ne i j hi hj lt eq
  have down : ¬ j < i := fun lt => ne j i hj hi lt eq.symm
  omega

theorem upper (A : Alphabet (rank (m := m))) (bound : (support Q).length + m ≤ m ^ k) :
    Exact Q (tests Q A.first k) := by
  rw [← capacity m k] at bound
  have valid (x) (v : Visible Q x) : (support Q).idxOf x < (available m k).length :=
    Nat.lt_of_lt_of_le (List.idxOf_lt_length ((mem Q x).mpr v)) (by omega)
  apply sufficient A
  constructor
  · intro x v a
    obtain ⟨i,ne⟩ := (available_iff _).mp (List.getElem_mem (valid x v)) a
    refine ⟨i,?_⟩
    rw [tests,List.getElem?_eq_getElem (valid x v)]
    exact fun _ h => ne (Tree.node.inj h).1
  · intro x y vx vy h
    have eq : (available m k)[(support Q).idxOf x]'(valid x vx) =
        (available m k)[(support Q).idxOf y]'(valid y vy) := by
      funext i
      have e := h i
      rw [tests,tests,List.getElem?_eq_getElem (valid x vx),List.getElem?_eq_getElem (valid y vy)]
        at e
      exact (Tree.node.inj e).1
    have same := unique (List.Pairwise.filter _ (words_nodup m k)) eq
    have hx := idx ((mem Q x).mpr vx)
    rw [same,idx ((mem Q y).mpr vy)] at hx
    exact Option.some.inj hx.symm

/-- For k positive, k complete rows characterize the pattern among all
    generalizations exactly when there are enough nonconstant words. -/
theorem optimum (A : Alphabet (rank (m := m))) :
    (∃ f : Fin k → X → Tree (rank (m := m)), Exact Q f) ↔
      (support Q).length + m ≤ m ^ k :=
  ⟨fun ⟨f,e⟩ => lower Q A f e,fun bound => ⟨_,upper Q A bound⟩⟩

theorem binary (A : Alphabet (rank (m := 2))) (P : Tuple (rank (m := 2)) n X) :
    (∃ f : Fin k → X → Tree (rank (m := 2)), Exact P f) ↔ Bits.length P ≤ k :=
  (optimum P A).trans (length_iff P k).symm

end JCA.Maximal.Samples.Constants
