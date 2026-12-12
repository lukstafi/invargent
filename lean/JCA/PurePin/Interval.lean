import JCA.PurePin.Criterion

namespace JCA.PurePin
open Pattern Partition LinearExamples
open GroundPin renaming Alphabet → Kit
variable {S H : Type} {rank : S → Nat}

namespace Compress
variable {X : Type}

def ticks (s h : Nat) := List.range' s h

theorem mem_ticks {s h i : Nat} : i ∈ ticks s h ↔ s ≤ i ∧ i < s+h := by
  simp only [ticks,List.mem_range',Nat.one_mul]
  exact ⟨fun ⟨_,_,_⟩ => by omega,fun _ => ⟨i-s,by omega,by omega⟩⟩

def events (xs : List X) (h s : X → Nat) :=
  Decision.distinct (xs.flatMap fun x => ticks (s x) (h x))

def before (ts : List Nat) (k : Nat) := (ts.filter fun i => decide (i < k)).length

theorem budget (xs : List X) (h s : X → Nat) : (events xs h s).length ≤ (xs.map h).sum := by
  have le : (events xs h s).length ≤
      (xs.flatMap fun x => ticks (s x) (h x)).length :=
    length_le_cover (Decision.distinct_nodup _)
      (fun _ m => (Decision.mem_distinct _ _).mp m)
  simpa [List.length_flatMap,ticks] using le

theorem intro_ticks {xs : List X} {x : X} (mem : x ∈ xs) (h s : X → Nat) {i : Nat}
    (hit : i ∈ ticks (s x) (h x)) : i ∈ events xs h s :=
  (Decision.mem_distinct _ _).mpr (List.mem_flatMap.mpr ⟨x,mem,hit⟩)

theorem split (ts : List Nat) (a b : Nat) :
    before ts (a+b) = before ts a +
      (ts.filter fun i => decide (a ≤ i ∧ i < a+b)).length := by
  induction ts with
  | nil => rfl
  | cons i ts ih =>
    unfold before at *
    by_cases l : i < a
    · have t : i < a+b := by omega
      simp [l,t,Nat.not_le_of_gt l,ih,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
    · by_cases r : i < a+b
      · simp [l,r,Nat.le_of_not_gt l,ih,Nat.add_assoc]
      · simp [l,r,ih]

theorem keep {xs : List X} {x : X} (mem : x ∈ xs) (h s : X → Nat) :
    before (events xs h s) (h x+s x) = h x + before (events xs h s) (s x) := by
  let part := (events xs h s).filter fun i => decide (s x ≤ i ∧ i < s x + h x)
  have eq (i) : i ∈ part ↔ i ∈ ticks (s x) (h x) := by
    simp only [part,List.mem_filter,decide_eq_true_eq,← mem_ticks]
    exact ⟨And.right,fun hit => ⟨intro_ticks mem _ _ hit,hit⟩⟩
  have nd : part.Nodup := List.Pairwise.filter _ (Decision.distinct_nodup _)
  have len : part.length = (ticks (s x) (h x)).length :=
    Nat.le_antisymm (length_le_cover nd (fun i => (eq i).mp))
      (length_le_cover (List.nodup_range' 1) (fun i => (eq i).mpr))
  rw [Nat.add_comm (h x),split,Nat.add_comm (h x)]
  simp only [ticks,List.length_range'] at len
  exact congrArg (_ + ·) len

end Compress

end JCA.PurePin
