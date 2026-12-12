import JCA.Thesis.Scope
import JCA.Thesis.Budget

/- Relate the causal strategies used in the compiler to ordinary
   nested first-order quantifiers. A tape here can have a different
   carrier at every coordinate. -/
namespace JCA.Thesis.Quantifiers

variable {I : Type} {A : I → Type} (q : Schedule I)

abbrev Tape (A : I → Type) := (i : I) → A i

/-- A list order need only respect universal/existential dependencies.
    Two universal moves or two existential moves may be exchanged. -/
def Earlier (i j : I) :=
  i ≠ j ∧ (q.input i → ¬ q.input j → q.time i < q.time j) ∧
    (q.input j → ¬ q.input i → ¬ q.time j < q.time i)

def Ordered (xs : List I) := xs.Pairwise (Earlier q)

def Before (xs : List I) (a b : Tape A) (i : I) :=
  ∀ j ∈ xs, q.input j → q.time j < q.time i → a j = b j

/-- At an intermediate point, coordinates already played are fixed
    to the current environment. Only remaining moves use the tape. -/
structure Legal (xs : List I) (r : Tape A) (f : Tape A → Tape A) : Prop where
  fixed : ∀ a i, i ∉ xs → f a i = r i
  copy : ∀ a i, i ∈ xs → q.input i → f a i = a i
  causal : ∀ a b i, i ∈ xs → ¬ q.input i → Before q xs a b i → f a i = f b i

def Wins (xs : List I) (P : Tape A → Prop) (r : Tape A) :=
  ∃ f, Legal q xs r f ∧ ∀ a, P (f a)

variable [DecidableEq I]

def write (r : Tape A) (i : I) (v : A i) : Tape A :=
  fun j => if h : i = j then h ▸ v else r j

@[simp] theorem at_write (r : Tape A) (i : I) (v : A i) : write r i v i = v := by
  simp [write]

theorem away {i j : I} (ne : i ≠ j) (r : Tape A) (v : A i) :
    write r i v j = r j := by simp [write,ne]

def Holds (P : Tape A → Prop) : List I → Tape A → Prop
  | [],r => P r
  | i :: xs,r =>
    (q.input i → ∀ v : A i, Holds P xs (write r i v)) ∧
    (¬ q.input i → ∃ v : A i, Holds P xs (write r i v))

variable {q} {P : Tape A → Prop} {r : Tape A} {i : I} {xs : List I}
    (first : ∀ j ∈ xs, Earlier q i j)
include first

omit [DecidableEq I] in
theorem missing : i ∉ xs := fun mem => (first i mem).1 rfl

theorem universal (all : q.input i) :
    Wins q (i :: xs) P r ↔ ∀ v, Wins q xs P (write r i v) := by
  have miss := missing first
  constructor
  · rintro ⟨f,l,ok⟩ v
    refine ⟨fun a => f (write a i v),⟨?_,?_,?_⟩,fun a => ok _⟩
    · intro a j hj
      by_cases e : i = j
      · subst j; rw [l.copy _ i (by simp) all,at_write,at_write]
      · rw [l.fixed _ j (by simp [Ne.symm e,hj]),away e]
    · intro a j hj hu
      rw [l.copy _ j (by simp [hj]) hu,away (first j hj).1]
    · intro a b j hj ho same
      apply l.causal _ _ j (by simp [hj]) ho
      intro k hk hu lt
      rcases List.mem_cons.mp hk with rfl | mem
      · rw [at_write,at_write]
      · rw [away (first k mem).1,away (first k mem).1,same k mem hu lt]
  · intro allValues
    let f (v : A i) := (allValues v).choose
    have l (v : A i) : Legal q xs (write r i v) (f v) := (allValues v).choose_spec.1
    refine ⟨fun a => f (a i) a,⟨?_,?_,?_⟩,fun a => (allValues (a i)).choose_spec.2 a⟩
    · intro a j hj
      have ne : i ≠ j := by rintro rfl; exact hj (by simp)
      rw [(l _).fixed a j (fun h => hj (by simp [h])),away ne]
    · intro a j hj hu
      rcases List.mem_cons.mp hj with rfl | mem
      · rw [(l _).fixed a _ miss,at_write]
      · exact (l _).copy a j mem hu
    · intro a b j hj ho same
      rcases List.mem_cons.mp hj with rfl | mem
      · exact (ho all).elim
      · rw [same i (by simp) all ((first j mem).2.1 all ho)]
        exact (l _).causal a b j mem ho (fun k h => same k (by simp [h]))

theorem existential (out : ¬ q.input i) :
    Wins q (i :: xs) P r ↔ ∃ v, Wins q xs P (write r i v) := by
  have miss := missing first
  constructor
  · rintro ⟨f,l,ok⟩
    refine ⟨f r i,f,⟨?_,?_,?_⟩,ok⟩
    · intro a j hj
      by_cases e : i = j
      · subst j
        rw [at_write]
        apply l.causal a r i (by simp) out
        intro k hk hu lt
        rcases List.mem_cons.mp hk with rfl | mem
        · exact (out hu).elim
        · exact ((first k mem).2.2 hu out lt).elim
      · rw [l.fixed _ j (by simp [Ne.symm e,hj]),away e]
    · exact fun a j hj => l.copy a j (by simp [hj])
    · intro a b j hj ho same
      apply l.causal a b j (by simp [hj]) ho
      intro k hk hu lt
      rcases List.mem_cons.mp hk with rfl | mem
      · exact (out hu).elim
      · exact same k mem hu lt
  · rintro ⟨v,f,l,ok⟩
    refine ⟨f,⟨?_,?_,?_⟩,ok⟩
    · intro a j hj
      have ne : i ≠ j := by rintro rfl; exact hj (by simp)
      rw [l.fixed a j (fun h => hj (by simp [h])),away ne]
    · intro a j hj hu
      rcases List.mem_cons.mp hj with rfl | mem
      · exact (out hu).elim
      · exact l.copy a j mem hu
    · intro a b j hj ho same
      rcases List.mem_cons.mp hj with rfl | mem
      · rw [l.fixed a _ miss,l.fixed b _ miss]
      · exact l.causal a b j mem ho (fun k h => same k (by simp [h]))

omit first in
theorem holds_iff (order : Ordered q xs) :
    Holds q P xs r ↔ Wins q xs P r := by
  induction xs generalizing r with
  | nil =>
    constructor
    · intro h
      exact ⟨fun _ => r,⟨fun _ _ _ => rfl,by simp,by simp⟩,fun _ => h⟩
    · rintro ⟨f,l,ok⟩
      have e : f r = r := funext (fun i => l.fixed r i (by simp))
      exact e ▸ ok r
  | cons i xs ih =>
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp order
    rw [Holds]
    by_cases h : q.input i
    · rw [universal first h]
      simp [h,ih tail]
    · rw [existential first h]
      simp [h,ih tail]

end JCA.Thesis.Quantifiers

namespace JCA.Thesis.Quantifiers

theorem single {I V : Type} [DecidableEq I] (q : Schedule I) (P : (I → V) → Prop)
    {xs : List I} (all : ∀ i, i ∈ xs) (order : Ordered q xs) (init : I → V) :
    Holds (A := fun _ => V) q P xs init ↔ q.Wins P := by
  rw [holds_iff order]
  constructor
  · rintro ⟨f,l,ok⟩
    exact ⟨f,⟨fun a i => l.copy a i (all i),
      fun a b i hi h => l.causal a b i (all i) hi (fun j _ => h j)⟩,ok⟩
  · rintro ⟨f,l,ok⟩
    exact ⟨f,⟨fun _ i miss => (miss (all i)).elim,fun a i _ => l.copy a i,
      fun a b i _ hi h => l.causal a b i hi (fun j => h j (all j))⟩,ok⟩

variable {S K X : Type} {F : Signature S K} {V Y : S → Type}

def domain (F : Signature S K) (V : S → Type) : Name X Y → Type
  | .inl _ => Ty F V
  | .inr ⟨s,_⟩ => V s

abbrev All (F : Signature S K) (V : S → Type) (X : Type) (Y : S → Type) :=
  Tape (domain (X := X) (Y := Y) F V)

def flatten (r : Row F V X Y) : All F V X Y
  | .inl x => r.types x
  | .inr ⟨s,y⟩ => r.side s y

def row (a : All F V X Y) : Row F V X Y :=
  ⟨fun x => a (.inl x),fun s y => a (.inr ⟨s,y⟩)⟩

def schedule (q : Prefix X Y) : Schedule (Name X Y) where
  input := Sum.elim q.types.input (fun i => (q.side i.1).input i.2)
  time := Sum.elim q.types.time (fun i => (q.side i.1).time i.2)

variable {q : Prefix X Y} {xs : List (Name X Y)}

theorem before_row {a b : All F V X Y} {i : Name X Y}
    (all : ∀ j, j ∈ xs) (same : Before (schedule q) xs a b i) :
    q.Before (row a) (row b) ((schedule q).time i) :=
  ⟨fun x => same (.inl x) (all _),fun s y => same (.inr ⟨s,y⟩) (all _)⟩

theorem before_flatten {a b : Row F V X Y} {i : Name X Y}
    (same : q.Before a b ((schedule q).time i)) :
    Before (schedule q) xs (flatten a) (flatten b) i := by
  rintro (x | ⟨s,y⟩) _
  · exact same.1 x
  · exact same.2 s y

/-- The strategy formulation used by the mixed compiler agrees with the
    ordinary first-order interpretation of any corresponding prefix. -/
theorem mixed [DecidableEq (Name X Y)] (P : Row F V X Y → Prop)
    (all : ∀ i, i ∈ xs) (order : Ordered (schedule q) xs) (init : Row F V X Y) :
    Holds (schedule q) (fun a => P (row a)) xs (flatten init) ↔ q.Wins P := by
  rw [holds_iff order]
  constructor
  · rintro ⟨f,l,ok⟩
    refine ⟨fun a => row (f (flatten a)),⟨?_,?_,?_,?_⟩,fun a => ok (flatten a)⟩
    · exact fun a x => l.copy _ (.inl x) (all _)
    · exact fun a s y => l.copy _ (.inr ⟨s,y⟩) (all _)
    · exact fun a b x hx h => l.causal _ _ (.inl x) (all _) hx (before_flatten h)
    · exact fun a b s y hy h => l.causal _ _ (.inr ⟨s,y⟩) (all _) hy (before_flatten h)
  · rintro ⟨f,l,ok⟩
    refine ⟨fun a => flatten (f (row a)),⟨fun _ i miss => (miss (all i)).elim,?_,?_⟩,
      fun a => ok (row a)⟩
    · rintro a (x | ⟨s,y⟩) _ h
      · exact l.typeInput _ x h
      · exact l.sideInput _ s y h
    · rintro a b (x | ⟨s,y⟩) _ h same
      · exact l.typeCausal _ _ x h (before_row all same)
      · exact l.sideCausal _ _ s y h (before_row all same)

end JCA.Thesis.Quantifiers

namespace JCA.Thesis.Quantifiers

variable {I : Type} (q : Schedule I) [DecidablePred q.input]

/-- Structural insertion sort keeps the complete finite checker reducible
    inside the kernel, including its rejection tests. -/
def insert (i : I) : List I → List I
  | [] => [i]
  | j :: js => if q.block i ≤ q.block j then i::j::js else j::insert i js

theorem mem_insert {i j : I} {xs : List I} :
    j ∈ insert q i xs ↔ j = i ∨ j ∈ xs := by
  induction xs with
  | nil => simp [insert]
  | cons k xs ih =>
    rw [insert]
    split
    · simp
    · simp only [List.mem_cons,ih]
      exact or_left_comm

theorem insert_ordered {i : I} {xs : List I} (miss : i ∉ xs)
    (order : xs.Pairwise (fun u v => u ≠ v ∧ q.block u ≤ q.block v)) :
    (insert q i xs).Pairwise (fun u v => u ≠ v ∧ q.block u ≤ q.block v) := by
  induction xs with
  | nil => simp [insert]
  | cons j js ih =>
    rw [insert]
    have first := (List.pairwise_cons.mp order).1
    split
    · rename_i le
      refine List.pairwise_cons.mpr ⟨?_,order⟩
      intro k mem
      have diff : i ≠ k := by rintro rfl; exact miss mem
      refine ⟨diff,?_⟩
      rcases List.mem_cons.mp mem with rfl | m
      · exact le
      · exact Nat.le_trans le (first k m).2
    · rename_i gt
      refine List.pairwise_cons.mpr ⟨?_,ih (fun h => miss (List.mem_cons.mpr (.inr h)))
        (List.pairwise_cons.mp order).2⟩
      intro k mem
      rcases (mem_insert q).mp mem with rfl | m
      · exact ⟨fun eq => miss (List.mem_cons.mpr (.inl eq.symm)),Nat.le_of_not_ge gt⟩
      · exact first k m

def sort : List I → List I
  | [] => []
  | i::xs => insert q i (sort xs)

@[simp] theorem mem_sort {i : I} {xs : List I} : i ∈ sort q xs ↔ i ∈ xs := by
  induction xs <;> simp_all [sort,mem_insert]

theorem sort_correct {xs : List I} (nd : xs.Nodup) :
    (sort q xs).Pairwise (fun u v => u ≠ v ∧ q.block u ≤ q.block v) := by
  induction xs with
  | nil => simp [sort]
  | cons _ _ ih =>
    rw [sort]
    obtain ⟨miss,tail⟩ := List.nodup_cons.mp nd
    exact insert_ordered q (by simpa) (ih tail)

variable [DecidableEq I]

/-- Remove duplicate names and put outputs before inputs at a tie. -/
def orderedNames (xs : List I) := sort q (Tuples.distinct xs)

theorem orderedNames_spec {xs : List I} (cover : ∀ i, i ∈ xs) :
    (∀ i, i ∈ orderedNames q xs) ∧ Ordered q (orderedNames q xs) := by
  refine ⟨fun i => by simp [orderedNames,cover i],?_⟩
  apply (sort_correct q (Tuples.nodup_distinct xs)).imp
  intro i j h
  have earlier : q.block i ≤ q.block j := h.2
  refine ⟨h.1,?_,?_⟩
  · intro hi hj
    simp [Schedule.block,hi,hj] at earlier
    omega
  · intro hj hi
    simp [Schedule.block,hi,hj] at earlier
    omega

end JCA.Thesis.Quantifiers
