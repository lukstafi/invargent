import DatatypeInvariants
import InvarGenT.Closure.Iteration

namespace InvarGenT.Closure
variable {B I : Type} (rule : I → List I → Prop) (bound : B → I → Prop)

def Facts (bs : List B) (i : I) := ∀ b ∈ bs, bound b i

def Implied (bs : List B) (b : B) :=
  ∀ i fields, rule i fields → (∀ j ∈ fields, Facts bound bs j) → bound b i

namespace Search
variable [DecidableEq B] (S : Search B)

def Reliable := ∀ bs b, b ∈ S.pool → S.ask bs b = .proved → Implied rule bound bs b
def Refutes := ∀ bs b, b ∈ S.pool → S.ask bs b = .refuted → ¬ Implied rule bound bs b

theorem prev {n : Nat} {i : I} (h : Facts bound (S.round (n+1)) i) :
    Facts bound (S.round n) i := fun b mem => h b (S.kept mem)

/-- A retained bound may depend on a query many rounds ago. Its
    premises still hold because every later round retained them too. -/
theorem rounds (trust : Reliable rule bound S) :
    Rounds rule (fun n => Facts bound (S.round n)) where
  initial _ := fun _ mem => by cases mem
  step := by
    intro n i fields ctor prev b mem
    induction n with
    | zero =>
      obtain ⟨inPool,old|proved⟩ := (S.step 0 _).mp mem
      · cases old
      · exact trust _ _ inPool proved _ _ ctor prev
    | succ k ih =>
      obtain ⟨inPool,old|proved⟩ := (S.step _ _).mp mem
      · exact ih (fun j h => S.prev bound (prev j h)) old
      · exact trust _ _ inPool proved _ _ ctor prev

theorem holds {V : Type} {has : V → I → Prop} (coverage : Unfolds rule has)
    (trust : Reliable rule bound S) : ∀ v i, has v i → Facts bound S.solve.1 i := by
  rw [S.solved]
  exact datatype_invariants _ coverage (S.rounds rule bound trust) _

/-- Any list closed under one-step semantic implication contains every
    derived bound. This needs only the positive solver answers. -/
def Closed (bs : List B) := ∀ b ∈ S.pool, Implied rule bound bs b → b ∈ bs

theorem least (trust : Reliable rule bound S) (bs : List B) (closed : S.Closed rule bound bs) :
    ∀ b ∈ S.solve.1, b ∈ bs := by
  rw [S.solved]
  generalize S.pool.length = k
  induction k with
  | zero => intro b h; cases h
  | succ k ih =>
    intro b mem
    obtain ⟨inPool,old|proved⟩ := (S.step _ _).mp mem
    · exact ih _ old
    · apply closed b inPool
      intro i fields ctor prev
      exact trust _ _ inPool proved _ _ ctor
        (fun j hj c hc => prev j hj c (ih c hc))

/-- The converse needs trustworthy negative answers and a complete last
    pass. A timeout anywhere rules out using the completeness flag. -/
theorem closed (negative : Refutes rule bound S) (complete : S.solve.2 = true) :
    S.Closed rule bound S.solve.1 := by
  intro b mem yes
  exact Classical.byContradiction fun no => negative _ _ mem (S.full complete mem no) yes

end Search
end InvarGenT.Closure
