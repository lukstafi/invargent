import JCA.PureRun.Path

namespace JCA.PureRun.Shared
open Partition (nd_map names_nd names_size names length_le_count count_cons)
open GroundPin renaming Alphabet → Kit
open Pattern
variable {S X I : Type} {rank : S → Nat} (A : Kit rank) (p : Packet)
    (G : DAG.Graph rank X I)

/-- Count all constructor labels and all pointers in a graph's
    enumerated gates. Repeated entries in the roster count again. -/
def footprint :=
  (G.space.list.map fun i => 1 + (G.read i).children.length).sum

private theorem charge (xs : List I) (r : Nat) :
    xs.length + Partition.count xs (fun i => (G.read i).children.length = r)*r ≤
      (xs.map fun i => 1 + (G.read i).children.length).sum := by
  classical
  induction xs with
  | nil => simp
  | cons i xs ih =>
    rw [List.length_cons,count_cons,List.map_cons,List.sum_cons,Nat.add_mul]
    split <;> simp only [Nat.one_mul,Nat.zero_mul] <;> omega

/-- Allow an arbitrary graph, even with extra inputs and unused
    nodes. Any choice of roots for this sample incurs both bounds. -/
theorem optimal {t : I → Pattern rank X} (den : G.Denotes t)
    (roots : ∀ x, ∃ i, t i = lift (A.spine (p.height x))) :
    peak p.labels+1 ≤ G.space.list.length ∧
    1 + peak p.labels*(1+rank A.g) ≤ footprint G := by
  obtain ⟨x,atMax⟩ := peak_in p
  obtain ⟨i,eq⟩ := roots x
  rw [atMax] at eq
  have below := path A den eq
  let n := peak p.labels
  obtain ⟨sel,hs⟩ := Classical.skolem.mp (fun j : Fin (n+1) =>
    below j.val (Nat.le_of_lt_succ j.isLt))
  have inj {a b} (same : sel a = sel b) : a = b :=
    Fin.ext (different A ((hs a).symm.trans ((congrArg t same).trans (hs b))))
  have gates : n+1 ≤ G.space.list.length := by
    have le := Partition.length_le_cover (nd_map (names_nd _) (f := sel)
      (fun _ _ e => inj e)) (fun j _ => G.space.complete j)
    simpa only [List.length_map,names_size] using le
  have full : n ≤ Partition.count G.space.list (fun i => (G.read i).children.length = rank A.g) := by
    let steps := fun j : Fin n => sel j.succ
    have nd := nd_map (names_nd n) (f := steps) (fun _ _ e => Fin.succ_inj.mp (inj e))
    have use (j) (hj : j ∈ (names n).map steps) :
        j ∈ G.space.list ∧ (G.read j).children.length = rank A.g := by
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hj
      exact ⟨G.space.complete _,(predecessor A den (hs a.succ)).1⟩
    simpa only [List.length_map,names_size] using length_le_count nd use
  refine ⟨gates,Nat.le_trans ?_ (charge G G.space.list (rank A.g))⟩
  rw [Nat.mul_add,Nat.mul_one]
  have := Nat.mul_le_mul_right (rank A.g) full
  unfold n at *
  omega

theorem attains : (table A (peak p.labels)).size = peak p.labels+1 ∧
    footprint (DAG.graph (table A (peak p.labels))) = 1+peak p.labels*(1+rank A.g) :=
  ⟨Vector.size_toArray _,table_size A _⟩

end JCA.PureRun.Shared
