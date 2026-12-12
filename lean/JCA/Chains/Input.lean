import JCA.Chains.Reduction
import JCA.Instance.Circuit

namespace JCA.Chains
variable {I C X A : Type}

def ClosedList (ts : List (Data A)) :=
  ∀ l r, Data.fork l r ∈ ts → l ∈ ts ∧ r ∈ ts

namespace System

/-- n bounds each table of the instance. Shared subterms need be listed
    only once even if repeated within or between source goals. -/
structure Input (R : System I C X) (n : Nat) where
  terms : List (Term C X)
  ground : List (Data C)
  lhs : ∀ i, R.lhs i ∈ terms
  rhs : ∀ i, R.rhs i ∈ terms
  left : ∀ i e, e ∈ R.rules i → e.1 ∈ ground
  right : ∀ i e, e ∈ R.rules i → e.2 ∈ ground
  closed : ClosedList terms
  closedGround : ClosedList ground
  termsBound : terms.length ≤ n
  groundBound : ground.length ≤ n
  goals : R.goals.items.length ≤ n
  constants : R.constants.items.length ≤ n
  variables : R.variables.items.length ≤ n
  rules : ∀ i, (R.rules i).length ≤ n

namespace Input
variable {R : System I C X} {n : Nat} (B : R.Input n)

/-- The extra reference colour adds one goal and at most one new term. -/
def augment : R.augment.Input (n+1) where
  terms := .leaf (.inl R.base) :: B.terms
  ground := B.ground
  lhs i := by cases i with
    | none => exact .head _
    | some j => exact .tail _ (B.lhs j)
  rhs i := by cases i with
    | none => exact .head _
    | some j => exact .tail _ (B.rhs j)
  left i e h := by cases i with
    | none => cases h
    | some j => exact B.left j e h
  right i e h := by cases i with
    | none => cases h
    | some j => exact B.right j e h
  closed := by
    intro l r h
    have tail : Data.fork l r ∈ B.terms := (List.mem_cons.mp h).resolve_left (by simp)
    exact ⟨.tail _ (B.closed l r tail).1,.tail _ (B.closed l r tail).2⟩
  closedGround := B.closedGround
  termsBound := Nat.succ_le_succ B.termsBound
  groundBound := Nat.le_succ_of_le B.groundBound
  goals := by simpa [System.augment] using B.goals
  constants := Nat.le_succ_of_le B.constants
  variables := Nat.le_succ_of_le B.variables
  rules i := by cases i with
    | none => exact Nat.zero_le _
    | some j => exact Nat.le_succ_of_le (B.rules j)

theorem pairs_length {Y Z : Type} (as : Binary.Cover Y) (bs : Binary.Cover Z)
    (a : as.items.length ≤ n) (b : bs.items.length ≤ n) :
    (pairs as bs).items.length ≤ n*n := by
  exact Nat.le_trans (Binary.Graph.length_flatMap _ _ n (fun _ _ => by simpa))
    (Nat.mul_le_mul_right n a)

include B

theorem data_length : R.data.items.length ≤ n*n :=
  pairs_length R.goals R.variables B.goals B.variables

theorem letters_length : R.letters.items.length ≤ n*n + 3 := by
  have h := pairs_length R.goals R.constants B.goals B.constants
  simp only [letters,List.length_cons,List.length_map]
  omega

theorem table_length : R.table.length ≤ 3*(n*n) + n := by
  have bound (i : I) (_ : i ∈ R.goals.items) : (R.tags i).length ≤ 3*n+1 := by
    simp only [tags,List.length_cons,List.length_append,List.length_map]
    have := B.rules i
    have := B.constants
    omega
  have h := Nat.le_trans (Binary.Graph.length_flatMap _ _ _ bound)
    (Nat.mul_le_mul_right _ B.goals)
  rw [Nat.mul_add,Nat.mul_one,← Nat.mul_assoc,Nat.mul_comm n 3,Nat.mul_assoc] at h
  exact h

theorem tags_bound [DecidableEq I] [DecidableEq C] :
    R.alphabet.bound ≤ 4*(n*n) + n + 7 := by
  change R.table.length + 1 + (R.letters.sum allGoals).items.length ≤ _
  rw [Binary.Cover.sum,List.length_append,List.length_map,List.length_map]
  have : allGoals.items.length = 3 := rfl
  have := B.letters_length
  have := B.table_length
  omega

end Input
end System
end JCA.Chains

namespace JCA.Chains
variable {I C X A : Type}

def subterms : Data A → List (Data A)
  | .leaf c => [.leaf c]
  | .fork l r => .fork l r :: (subterms l ++ subterms r)

theorem subterms_mem (t : Data A) : t ∈ subterms t := by cases t <;> exact .head _

theorem closed_subterms (t : Data A) : ClosedList (subterms t) := by
  induction t with
  | leaf c => simp [ClosedList,subterms]
  | fork l r ih jh =>
    intro u v h
    rw [subterms] at h ⊢
    rcases List.mem_cons.mp h with e | others
    · cases e
      exact ⟨.tail _ (List.mem_append_left _ (subterms_mem _)),
        .tail _ (List.mem_append_right _ (subterms_mem _))⟩
    · rcases List.mem_append.mp others with a | b
      · exact ⟨.tail _ (List.mem_append_left _ (ih u v a).1),
          .tail _ (List.mem_append_left _ (ih u v a).2)⟩
      · exact ⟨.tail _ (List.mem_append_right _ (jh u v b).1),
          .tail _ (List.mem_append_right _ (jh u v b).2)⟩

theorem closed_forest (ts : List (Data A)) : ClosedList (ts.flatMap subterms) := by
  intro l r h
  obtain ⟨t,mem,occ⟩ := List.mem_flatMap.mp h
  have kids := closed_subterms t l r occ
  exact ⟨List.mem_flatMap.mpr ⟨t,mem,kids.1⟩,List.mem_flatMap.mpr ⟨t,mem,kids.2⟩⟩

namespace System
variable (R : System I C X)

def goalsWritten := R.goals.items.flatMap fun i => [R.lhs i,R.rhs i]
def rulesWritten := R.goals.items.flatMap R.rules
def sidesWritten := R.rulesWritten.flatMap fun e => [e.1,e.2]
def writtenSize :=
  (R.goalsWritten.flatMap subterms).length + (R.sidesWritten.flatMap subterms).length +
  R.goals.items.length + R.constants.items.length + R.variables.items.length +
  R.rulesWritten.length

theorem rule_mem (i : I) (e : Hyp C) (h : e ∈ R.rules i) : e ∈ R.rulesWritten :=
  List.mem_flatMap.mpr ⟨i,R.goals.complete _,h⟩

private theorem part_length {A B : Type} {xs : List A} {f : A → List B}
    {x : A} (h : x ∈ xs) : (f x).length ≤ (xs.flatMap f).length := by
  induction xs with
  | nil => cases h
  | cons a xs ih =>
    rw [List.flatMap_cons,List.length_append]
    rcases List.mem_cons.mp h with rfl | mem
    · omega
    · have := ih mem; omega

/-- One explicit size witness counts the fully written trees.
    A shorter shared graph may be supplied instead. -/
def finite : R.Input R.writtenSize where
  terms := R.goalsWritten.flatMap subterms
  ground := R.sidesWritten.flatMap subterms
  lhs i := List.mem_flatMap.mpr ⟨_,List.mem_flatMap.mpr
    ⟨i,R.goals.complete _,.head _⟩, subterms_mem _⟩
  rhs i := List.mem_flatMap.mpr ⟨_,List.mem_flatMap.mpr
    ⟨i,R.goals.complete _,.tail _ (.head _)⟩,subterms_mem _⟩
  left i e h := List.mem_flatMap.mpr ⟨_,List.mem_flatMap.mpr
    ⟨e,R.rule_mem i e h,.head _⟩,subterms_mem _⟩
  right i e h := List.mem_flatMap.mpr ⟨_,List.mem_flatMap.mpr
    ⟨e,R.rule_mem i e h,.tail _ (.head _)⟩,subterms_mem _⟩
  closed := closed_forest _
  closedGround := closed_forest _
  termsBound := by unfold writtenSize; omega
  groundBound := by unfold writtenSize; omega
  goals := by unfold writtenSize; omega
  constants := by unfold writtenSize; omega
  variables := by unfold writtenSize; omega
  rules i := by
    have h : (R.rules i).length ≤ R.rulesWritten.length :=
      part_length (R.goals.complete i)
    unfold writtenSize; omega

end System
end JCA.Chains
