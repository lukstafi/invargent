import JCA.Partition.Forward
import JCA.Partition.Leaders

namespace JCA.Partition
open Pattern
variable {S : Type} {rank : S → Nat} {R : Instance}

namespace Success

variable (W : Success rank R)

noncomputable def value (i : R.Item) := (W.B (R.y i 0)).sub W.μ

def compiled (t : R.Token) :=
  (R.premise rank t).map W.B

theorem compiled_mem (t : R.Token) : W.compiled t ∈ (R.D rank).map (Eqn.map W.B) :=
  List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨t,mem_slots _,rfl⟩,rfl⟩

theorem item_equal (i : R.Item) (t : Fin (R.weight i + 1)) :
    (W.B (R.y i t)).sub W.μ = W.value i := by
  refine Fin.cases rfl (fun k => ?_) t
  exact (W.run.unifies _ (W.compiled_mem ⟨i,k⟩)).symm

/-- Positive weight gives at least one equation for every item. All
    positions of that item have the same unified value. -/
theorem located (A : Alphabet rank) (mono : Monadic rank) (i : R.Item) :
    ∃ j, occurs (W.leader j) (W.value i) := by
  let t : R.Token := ⟨i,⟨0,R.positive i⟩⟩
  exact (W.tight A mono _ (W.compiled_mem t)).2

noncomputable def assign (A : Alphabet rank) (mono : Monadic rank) (i : R.Item) :=
  (W.located A mono i).choose

theorem chosen (A : Alphabet rank) (mono : Monadic rank) (i : R.Item) (j : R.Group) :
    occurs (W.leader j) (W.value i) ↔ W.assign A mono i = j := by
  have here : occurs (W.leader (W.assign A mono i)) (W.value i) :=
    (W.located A mono i).choose_spec
  exact ⟨fun h => W.distinct (mono.unique here h),fun eq => eq ▸ here⟩

/-- Before unification each output of an item uses an input of the same
    assigned group. Its other symbols, if any, are unary. -/
theorem uses_group (A : Alphabet rank) (mono : Monadic rank)
    (i : R.Item) (t : Fin (R.weight i + 1)) :
    ∃ s, occurs (R.h (W.assign A mono i) s) (W.B (R.y i t)) := by
  have hit := (W.chosen A mono i _).mpr rfl
  rw [← W.item_equal i t] at hit
  obtain ⟨x,occ,substituted⟩ := (occurs_sub _ _ _).mp hit
  have allowed := (W.strategy.2 _ (R.existential _) x occ).1
  obtain ⟨⟨j,s⟩,rfl⟩ := (R.prefix_shape x).1.mp allowed
  change occurs _ (W.μ (R.h j s)) at substituted
  rw [W.assigned A mono] at substituted
  have eq : W.assign A mono i = j := W.distinct substituted
  exact ⟨s,by rw [eq]; exact occ⟩

/-- Charge just the B changed inputs of group j. A pivot that changes
    one of them requires an original equation of an item assigned to j. -/
theorem capacity_le (A : Alphabet rank) (mono : Monadic rank) (j : R.Group) :
    R.capacity ≤ R.load (W.assign A mono) j := by
  let P := occurs (rank := rank) (W.leader j)
  let xs := (row (fun _ : R.Group => R.capacity) j).map W.other
  have nd : xs.Nodup := by
    apply nd_map _ W.other_inj
    apply nd_map (names_nd _)
    intro x y h; cases h; rfl
  have width : xs.length = R.capacity := by rw [List.length_map,row_size]
  have changed (x) (mem : x ∈ xs) : compose W.ps x ≠ hole x := by
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp mem
    exact W.other_ne s
  have hit (x) (mem : x ∈ xs) : P (compose W.ps x) := by
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp mem
    change occurs (W.leader j) (W.μ (R.h s.row _))
    rw [W.assigned A mono,(mem_row s j).mp hs]
    exact rfl
  have up : Upward P := fun i h => ⟨i,h⟩
  have charge_j := charge mono A.base up W.run nd changed hit
  rw [width,count_map] at charge_j
  change R.capacity ≤ count (R.tokens.map (R.premise rank)) _ at charge_j
  rw [count_map] at charge_j
  rw [← R.load_count]
  apply Nat.le_trans charge_j
  apply count_mono
  intro t _ h
  exact (W.chosen A mono t.row j).mp h.2

theorem balanced (A : Alphabet rank) (mono : Monadic rank) :
    R.Balanced (W.assign A mono) :=
  R.saturate _ (W.capacity_le A mono)

end Success

namespace Instance

theorem reverse (A : Alphabet rank) (mono : Monadic rank) (answer : R.Target rank) :
    R.Feasible := by
  obtain ⟨W⟩ := success_of_target A answer
  exact ⟨_,W.balanced A mono⟩

/-- FSCD prop:partition, reduction equivalence. The source permits any
    number of positive weights with total equal to the sum of capacities. -/
theorem reduction (A : Alphabet rank) (mono : Monadic rank) (R : Instance) :
    R.Target rank ↔ R.Feasible :=
  ⟨reverse A mono,forward A⟩

end Instance
end JCA.Partition
