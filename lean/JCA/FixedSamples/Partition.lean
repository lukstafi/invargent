import JCA.FixedSamples.Leaves

namespace JCA.FixedSamples
variable {A B : Type} [DecidableEq A]

/-- Return a record so the compiler finishes preparing the lookup
    before it receives the query argument. -/
structure Representatives (A : Type) where
  ask : A → A

instance : CoeFun (Representatives A) (fun _ => A → A) := ⟨Representatives.ask⟩

/-- Collapse the old class of a onto the old class of b. Both representatives
    are cached in the closure. Each query calls the previous lookup once. -/
def merge (old : A → A) (a b : A) : Representatives A :=
  let x := old a
  let y := old b
  ⟨fun i => let z := old i; if z = x then y else z⟩

def partition : Links A → Representatives A
  | [] => ⟨id⟩
  | (a,b)::es => merge (partition es) a b

def ConstantOn (p : A → A) (f : A → B) := ∀ i j, p i = p j → f i = f j

theorem merge_iff (p : A → A) (a b : A) (f : A → B) :
    ConstantOn (merge p a b) f ↔ f a = f b ∧ ConstantOn p f := by
  constructor
  · intro ok
    refine ⟨ok a b ?_,fun i j h => ok i j (by simp [merge,h])⟩
    simp [merge]
  · rintro ⟨same,ok⟩ i j h
    have eq := (ok i a)
    have ej := (ok j a)
    unfold merge at h
    by_cases ia : p i = p a <;> by_cases ja : p j = p a
    · exact (eq ia).trans (ej ja).symm
    · simp [ia,ja] at h
      exact ((eq ia).trans same).trans (ok b j h)
    · simp [ia,ja] at h
      exact (ok i b h).trans (same.symm.trans (ej ja).symm)
    · simp [ia,ja] at h
      exact ok i j h

theorem partition_iff (D : Links A) (f : A → B) :
    Agrees D f ↔ ConstantOn (partition D) f := by
  induction D with
  | nil => exact ⟨fun _ i j h => congrArg f h,by simp [Agrees]⟩
  | cons e D ih =>
    obtain ⟨a,b⟩ := e
    rw [partition,merge_iff,← ih]
    simp [Agrees]

def Refines (p q : A → A) := ∀ i j, p i = p j → q i = q j

theorem refines (D C : Links A) : Refines (partition D) (partition (D ++ C)) :=
  (partition_iff D _).mp
    ((agrees_append D C _).mp ((partition_iff _ _).mpr (fun _ _ => id))).1

end JCA.FixedSamples
