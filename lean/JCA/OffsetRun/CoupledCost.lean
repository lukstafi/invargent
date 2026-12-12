import JCA.OffsetRun.CoupledProject
import JCA.OffsetRun.Tight

namespace JCA.OffsetRun.Coupled
open Offsets Packing Counting
variable {n m : Nat} {P : Type}

theorem visit (i : Fin n) : i ∈ range n := List.mem_ofFn.mpr ⟨i,rfl⟩

private theorem down (n k : Nat) (h : k ≤ n) :
    (LowerRun.descend n k h).Nodup ∧ ∀ i ∈ LowerRun.descend n k h, i.val < k := by
  induction k with
  | zero => simp [LowerRun.descend]
  | succ k ih =>
    obtain ⟨nd,lt⟩ := ih (Nat.le_of_succ_le h)
    rw [LowerRun.descend,List.nodup_cons]
    refine ⟨⟨fun hit => Nat.lt_irrefl k (lt _ hit),nd⟩,fun i m => ?_⟩
    rcases List.mem_cons.mp m with rfl|m
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (lt i m)

theorem descending (n : Nat) : (LowerRun.indices n).Nodup := (down n n (Nat.le_refl _)).1

private theorem weighted {X : Type} (xs : List X) (f : X → List Nat) :
    (xs.flatMap f).sum = (xs.map fun x => (f x).sum).sum := by
  induction xs <;> simp [*,join_sum]

theorem subgrid (h : 2*m ≤ n) (xs : List (Fin m)) (nd : xs.Nodup)
    (row : Fin m → List Nat) (w : Fin n → P → Nat) (ps : List P)
    (le : ∀ i, (row i).sum ≤ (ps.map (w (first h i))).sum) :
    (xs.flatMap row).sum ≤ Coverage.cost w ps := by
  have steps (is : List (Fin m)) : (is.flatMap row).sum ≤
      ((is.map (first h)).map fun x => (ps.map (w x)).sum).sum := by
    induction is with
    | nil => simp
    | cons i is ih =>
      rw [List.flatMap_cons,join_sum,List.map_cons,List.map_cons,List.sum_cons]
      exact Nat.add_le_add (le i) ih
  have inj (a b) (e : first h a = first h b) : a = b := by
    have eq := congrArg Fin.val e
    exact Fin.ext eq
  rw [Coverage.cost,Average.weight,weighted (range n)]
  exact Nat.le_trans (steps xs) (weight_sub _ (map_nodup nd inj) (fun x _ => visit x))

theorem project_cost (h : 2*m ≤ n) (w : Fin n → P → Nat) (ps : List P) :
    Coverage.cost (fun i => w (first h i)) ps ≤ Coverage.cost w ps :=
  subgrid h (range m) (distinct m) _ w ps (fun _ => Nat.le_refl _)

theorem trim_cost (h : 2*m ≤ n) (w : Fin n → Fin (n+1) → Nat) :
    labelSum (k := m) (fun i j => w (first h i) (port h j)) ≤ Coverage.cost w (range (n+1)) := by
  apply subgrid h _ (descending m)
  intro i
  have inj (a b) (e : port h a = port h b) : a = b := by
    have eq := congrArg Fin.val e
    exact Fin.ext eq
  have le := weight_sub (w (first h i)) (map_nodup (descending _) inj)
    (ys := range _) (fun x _ => visit x)
  rw [List.map_map] at le
  exact le

theorem unit_cost {w : Fin n → P → Nat} (pos : 0 < n) (positive : ∀ i j, 0 < w i j)
    (ok : Fits w) (ps : List P) (all : ∀ j, j ∈ ps) : 1 ≤ Coverage.cost w ps := by
  let i : Fin n := ⟨0,pos⟩
  have ex : Nonempty P := by
    apply Classical.byContradiction
    intro miss
    have eq : 0 = (1 : Int) := ok i 0 (fun _ => 1) fun j => (miss ⟨j⟩).elim
    contradiction
  obtain ⟨j⟩ := ex
  have hit : w i j ∈ (range n).flatMap (fun i => ps.map (w i)) :=
    List.mem_flatMap.mpr ⟨i,visit i,List.mem_map.mpr ⟨j,all j,rfl⟩⟩
  unfold Coverage.cost Average.weight
  obtain ⟨x,y,e⟩ := List.mem_iff_append.mp hit
  rw [e,join_sum,List.sum_cons]
  have := positive i j
  omega

end JCA.OffsetRun.Coupled
