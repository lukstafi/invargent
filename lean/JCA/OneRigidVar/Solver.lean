import JCA.OneRigidVar.Test
import JCA.OneRigidVar.Recognizer

/- Simultaneous rigid equations with a single shared variable.
   No equality on the goal indices is needed. -/
namespace JCA.OneRigidVar
open Chains RigidBits.Congruence

variable {I C : Type} [DecidableEq C]

def cover (n : Nat) : Binary.Cover (Option (Fin n)) where
  items := none :: (List.finRange n).map some
  complete
    | none => .head _
    | some i => .tail _ (List.mem_map.mpr ⟨i,List.mem_ofFn.mpr ⟨i,rfl⟩,rfl⟩)

def observations (base : C) (p q : Term C Unit) :=
  [inst (.leaf base) p,inst (.leaf base) q]

/-- One local test. The alphabet is shared, but each presentation
    supplies its own states, transitions and acceptance condition. -/
def goal (constants : Binary.Cover C) (base : C) (H : List (Hyp C))
    (p q : Term C Unit) : Recognizer C :=
  let E := observations base p q
  let δ := transition H E
  { State := Option (State H E)
    eq := inferInstance
    machine := {
      constants := constants
      states := cover _
      leaf := fun c => δ (.inl c)
      fork := fun a b => δ (.inr (a,b))
    }
    accept := fun k => test δ k p q }

theorem goal_iff (constants : Binary.Cover C) (base : C) (H : List (Hyp C))
    (p q : Term C Unit) (t : Data C) :
    (goal constants base H p q).accepts t ↔ Equates H (inst t p) (inst t q) := by
  let E := observations base p q
  have h : (goal constants base H p q).machine.eval t = eval H E t := by
    induction t with
    | leaf => rfl
    | fork l r ih jh => rw [TreeTest.Machine.eval,ih,jh]; rfl
  rw [Recognizer.accepts,h]
  exact test_iff H E (b := .leaf base) t (RigidBits.Congruence.covered H E _ (.head _))
    (RigidBits.Congruence.covered H E _ (.tail _ (.head _)))

variable (P : System I C Unit)

def localTest (i : I) := goal P.constants P.base (P.rules i) (P.lhs i) (P.rhs i)

def conjunction : List I → Recognizer C
  | [] => .all P.constants
  | i :: is => (localTest P i).combine (conjunction is) Bool.and

theorem conjunction_iff (is : List I) (t : Data C) :
    (conjunction P is).accepts t ↔
      ∀ i ∈ is, Equates (P.rules i) (inst t (P.lhs i)) (inst t (P.rhs i)) := by
  induction is with
  | nil => simp [conjunction,Recognizer.all,Recognizer.accepts]
  | cons i is ih =>
    rw [conjunction,Recognizer.accepts_combine,Bool.and_eq_true,localTest,goal_iff,ih]
    simp

/-- The product recognizes the complete solution language. -/
def recognize := conjunction P P.goals.items

theorem recognize_iff (t : Data C) :
    (recognize P).accepts t ↔ P.Solves (fun _ => t) := by
  simp only [recognize,conjunction_iff,P.goals.complete,true_implies,System.Solves,inst]

def solve : Option (Data C) := (recognize P).choose

theorem solve_sound {t : Data C} (h : solve P = some t) : P.Solves (fun _ => t) :=
  (recognize_iff P t).mp ((recognize P).chosen h).1

theorem solve_iff : (solve P).isSome ↔ ∃ d, P.Solves d := by
  rw [solve,Recognizer.choose_iff]
  constructor
  · rintro ⟨t,h⟩
    exact ⟨_,(recognize_iff P t).mp h⟩
  · rintro ⟨d,h⟩
    exact ⟨d (),(recognize_iff P _).mpr h⟩

def decideSolves : Decidable (∃ d, P.Solves d) :=
  decidable_of_iff _ (solve_iff P)

/-- A single factor per occurrence of a goal in the finite cover.
    Count the ground subterms with multiplicity and add one outside state. -/
def bound : List I → Nat
  | [] => 1
  | i :: is =>
    ((support (P.rules i) (observations P.base (P.lhs i) (P.rhs i))).length + 1) * bound is

theorem size_conjunction (is : List I) : (conjunction P is).size = bound P is := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    rw [conjunction,Recognizer.size_combine,ih,bound]
    simp [localTest,goal,Recognizer.size,cover]

theorem solve_bound {t : Data C} (h : solve P = some t) :
    ∃ xs, ClosedList xs ∧ t ∈ xs ∧ xs.length ≤ bound P P.goals.items := by
  let L := recognize P
  exact ⟨L.shared,L.closed,(L.chosen h).2,Nat.le_trans L.length_shared (Nat.le_of_eq (size_conjunction P _))⟩

end JCA.OneRigidVar
