import JCA.Partition.Reverse

namespace JCA.Partition.Instance
variable {S : Type} {rank : S → Nat} (R : Instance)

/-- Standard promise of 3-Partition. The inequalities clear denominators. -/
structure Three : Prop where
  number : R.items = 3 * R.groups
  range : ∀ i, R.capacity < 4 * R.weight i ∧ 2 * R.weight i < R.capacity

/-- An assignment gives each item exactly one target group. -/
def Triples := ∃ f, R.Balanced f ∧ ∀ j, (R.members f j).length = 3

namespace Three
variable {R} (promise : R.Three)
include promise

private theorem bounds (xs : List R.Item) (ne : xs ≠ []) :
    xs.length * R.capacity < 4 * (xs.map R.weight).sum ∧
    2 * (xs.map R.weight).sum < xs.length * R.capacity := by
  induction xs with
  | nil => contradiction
  | cons i xs ih =>
    rw [List.length_cons,Nat.succ_mul,List.map_cons,List.sum_cons]
    obtain ⟨low,high⟩ := promise.range i
    by_cases empty : xs = []
    · simp [empty,low,high]
    · obtain ⟨small,large⟩ := ih empty
      omega

theorem three_of_load (xs : List R.Item) (someGroup : R.Group)
    (success : (xs.map R.weight).sum = R.capacity) : xs.length = 3 := by
  have pos : 0 < R.capacity := by
    have size := promise.number
    have big := someGroup.isLt
    have := (promise.range ⟨0,by omega⟩).2
    omega
  have ne : xs ≠ [] := by
    rintro rfl
    simp at success
    omega
  have both := promise.bounds xs ne
  rw [success] at both
  have lo := Nat.lt_of_mul_lt_mul_right both.2
  have hi := Nat.lt_of_mul_lt_mul_right both.1
  omega

theorem iff_feasible : R.Triples ↔ R.Feasible := by
  constructor
  · rintro ⟨f,ok,_⟩; exact ⟨f,ok⟩
  · rintro ⟨f,ok⟩
    exact ⟨f,ok,fun j => promise.three_of_load _ j (ok j)⟩

/-- The prefix length and number of equations on unary input.
    Neither antecedent nor consequent contains a constructor symbol. -/
theorem size (rank : S → Nat) :
    R.width = 2 * (R.groups * R.capacity) + 4 * R.groups ∧
    (R.D rank).length + (R.C rank).length = 2 * (R.groups * R.capacity) ∧
    R.width + (R.D rank).length + (R.C rank).length ≤
      4 * (((names R.items).map R.weight).sum + R.items) := by
  obtain ⟨width,nD,nC⟩ := R.size rank
  rw [width,nD,nC,R.total,Nat.mul_succ,promise.number]
  omega

/-- The monadic, one-implication reduction in FSCD prop:partition. -/
theorem reduction (A : Alphabet rank) (mono : Monadic rank) :
    R.Target rank ↔ R.Triples :=
  (Instance.reduction A mono R).trans promise.iff_feasible.symm

end Three

end JCA.Partition.Instance

namespace JCA.Partition.Success
open Pattern
variable {S : Type} {rank : S → Nat} {R : Instance} (W : Success rank R)

/-- Erasing the names of all inputs leaves the same constructor word
    in every component of a given item. -/
theorem same_word (A : Alphabet rank) (mono : Monadic rank) (i : R.Item)
    (t : Fin (R.weight i + 1)) :
    (W.B (R.y i t)).sub (fun _ => hole ()) =
      (W.B (R.y i 0)).sub (fun _ => hole ()) := by
  let erase : R.Var → Pattern rank Unit := fun _ => hole ()
  have erase_sub (v : Fin (R.weight i + 1)) :
      ((W.B (R.y i v)).sub W.μ).sub erase = (W.B (R.y i v)).sub erase := by
    rw [sub_sub]
    apply congr_sub
    intro x occ
    have allowed := (W.strategy.2 _ (R.existential _) x occ).1
    obtain ⟨⟨j,s⟩,rfl⟩ := (R.prefix_shape x).1.mp allowed
    change (W.μ (R.h j s)).sub erase = hole ()
    rw [W.assigned A mono]
    rfl
  exact (erase_sub t).symm.trans ((congrArg (sub erase) (W.item_equal i t)).trans (erase_sub 0))

/-- The item assignment depends only on the bodies, even when guided
    unification can choose different paths or retain different leaders. -/
theorem assignment_unique (A : Alphabet rank) (mono : Monadic rank)
    (V : Success rank R) (same : W.B = V.B) :
    W.assign A mono = V.assign A mono := by
  funext i
  obtain ⟨s,hs⟩ := W.uses_group A mono i 0
  obtain ⟨t,ht⟩ := V.uses_group A mono i 0
  rw [same] at hs
  exact (R.h_inj (mono.unique hs ht)).1

end JCA.Partition.Success
