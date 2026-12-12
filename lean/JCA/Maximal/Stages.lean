import JCA.Maximal.Patterns

namespace JCA.Maximal
open Pattern Certificate

variable {S I X Y : Type} {rank : S → Nat} {n k : Nat}

def height (P : Tuple rank n X) :=
  (List.ofFn fun i => Decision.height (P i)).foldr max 0

theorem height_le {P : Tuple rank n X} :
    height P ≤ k ↔ ∀ i, Decision.Within k (P i) := by
  simp only [Decision.height_iff]
  constructor
  · exact fun h i => Nat.le_trans (le_max (List.mem_ofFn.mpr ⟨i,rfl⟩)) h
  · intro h
    apply max_le
    intro v m
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp m
    exact h i

theorem height_mono (A : Alphabet rank) {P : Tuple rank n X} {Q : Tuple rank n Y}
    (above : Above (inst P) (inst Q)) : height P ≤ height Q := by
  apply height_le.mpr
  intro i
  exact (Decision.height_iff _).mpr (Nat.le_trans ((bounds A P Q above).1 i)
    (le_max (List.mem_ofFn.mpr ⟨i,rfl⟩)))

theorem height_eq (A : Alphabet rank) {P : Tuple rank n X} {Q : Tuple rank n Y}
    (eq : inst P = inst Q) : height P = height Q :=
  Nat.le_antisymm (height_mono A (by rw [eq]; exact .refl _))
    (height_mono A (by rw [eq]; exact .refl _))

theorem sum_bound {T : Type} {f : T → Nat} {xs : List T}
    (h : ∀ x ∈ xs, f x ≤ k) : Thesis.Tuples.sum xs f ≤ xs.length * k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [Thesis.Tuples.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm _ k]
    exact Nat.add_le_add (h x (.head _)) (ih (fun y m => h y (.tail _ m)))

theorem leaf_cap {r : Nat} (arity : ∀ g, rank g ≤ r) {p : Pattern rank X}
    (h : Decision.Within k p) : leaves p ≤ volume r k := by
  induction k generalizing p with
  | zero => contradiction
  | succ k ih =>
    cases p with
    | hole => simp [volume,leaves]
    | node g args =>
      rw [leaves,volume]
      apply Nat.max_le.mpr
      refine ⟨Nat.le_add_right _ _,?_⟩
      have cap := sum_bound (xs := names (rank g)) (f := fun i => leaves (args i))
        (fun i _ => ih (h i))
      simp only [names,List.length_ofFn] at cap
      exact Nat.le_trans cap (Nat.le_trans (Nat.mul_le_mul_right _ (arity g))
        (Nat.le_add_left _ _))

def arity (rank : S → Nat) (letters : List S) := (letters.map rank).foldr max 0

theorem cap (letters : List S) (all : ∀ s, s ∈ letters)
    {P : Tuple rank n X} (shallow : height P ≤ k) :
    width P ≤ n * volume (arity rank letters) k := by
  have bound : ∀ g, rank g ≤ arity rank letters :=
    fun g => le_max (List.mem_map.mpr ⟨g,all g,rfl⟩)
  have h := sum_bound (xs := names n) (f := fun i => leaves (P i))
    (fun i _ => leaf_cap bound (height_le.mp shallow i))
  simp only [names,List.length_ofFn] at h
  exact h

variable (U : Fin n → Prop) [DecidablePred U] [DecidableEq S]
  (rows : List I) (letters : List S) (D C : I → Constraint rank (Fin n))

/-- At height k include enough names for every possible leaf. Any
    extension of an admissible member then occurs in the very same
    finite pool, possibly under a different numbering. -/
def bounded (k : Nat) : List (Candidate rank n) :=
  let labels := List.range (n * volume (arity rank letters) k)
  let raw := Decision.tuples n (fun _ => Decision.terms rank letters labels k)
  raw.filter (accepts U rows D C)

theorem bounded_sound (A : Alphabet rank) (all : ∀ i, i ∈ rows) (full : ∀ s, s ∈ letters)
    {P} (h : P ∈ bounded U rows letters D C k) :
    Admissible U D C (inst P) ∧ height P ≤ k := by
  obtain ⟨m,ok⟩ := List.mem_filter.mp h
  exact ⟨(accepts_iff U rows D C A all P).mp ok,
    height_le.mpr fun i => ((Decision.mem_terms full _).mp
      ((Decision.mem_tuples ..).mp m i)).1⟩

theorem bounded_complete (A : Alphabet rank) (all : ∀ i, i ∈ rows) (full : ∀ s, s ∈ letters)
    (P : Tuple rank n X) (ok : Admissible U D C (inst P)) (short : height P ≤ k) :
    ∃ Q ∈ bounded U rows letters D C k, inst Q = inst P := by
  obtain ⟨tag,lt,same⟩ := numbered A.base P
  let Q := fun i => (P i).sub (fun x => hole (tag x))
  have hq : height Q ≤ k := (height_eq A same).symm ▸ short
  have limit := Nat.le_trans (holes_bound P) (cap letters full short)
  refine ⟨Q,List.mem_filter.mpr ⟨(Decision.mem_tuples ..).mpr ?_,?_⟩,same⟩
  · intro i
    refine (Decision.mem_terms full _).mpr ⟨height_le.mp hq i,?_⟩
    intro x occ
    obtain ⟨y,h,hit⟩ := (occurs_sub ..).mp occ
    rw [show x = tag y from hit]
    exact List.mem_range.mpr (Nat.lt_of_lt_of_le (lt _ _ h) limit)
  · rw [accepts_iff U rows D C A all]
    exact (show inst Q = inst P from same).symm ▸ ok

end JCA.Maximal
