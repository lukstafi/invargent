import JCA.Thesis.Height

/- The replacement semantic iteration in the second thesis review.
   Check each premise against the stronger predicates and each conclusion
   against the previous ones. A stationary successful step solves the
   original system, including the residual and the required live guards. -/
namespace JCA.Thesis.Iteration

variable {S J R B A : Type} {rank : S → Nat} {Arg : J → Type}

abbrev State (rank : S → Nat) (Arg : J → Type) :=
  (j : J) → (Arg j → Tree rank) → Prop

def Included (I K : State rank Arg) := ∀ j t, I j t → K j t

structure Goal (rank : S → Nat) (Arg : J → Type) (R : Type) where
  holds : State rank Arg → R → Prop
  positive : ∀ {I K}, Included I K → ∀ r, holds I r → holds K r

namespace Goal

def pure (P : R → Prop) : Goal rank Arg R := ⟨fun _ => P,fun _ _ h => h⟩
def negative : Goal rank Arg R := pure (fun _ => False)

def call (j : J) (terms : R → Arg j → Tree rank) : Goal rank Arg R :=
  ⟨fun I r => I j (terms r),fun h r => h j (terms r)⟩

def both (G H : Goal rank Arg R) : Goal rank Arg R :=
  ⟨fun I r => G.holds I r ∧ H.holds I r,
    fun h r ok => ⟨G.positive h r ok.1,H.positive h r ok.2⟩⟩

def hide {X : Type} (G : Goal rank Arg (R × X)) : Goal rank Arg R where
  holds I r := ∃ x, G.holds I (r,x)
  positive := by
    rintro _ _ h r ⟨x,hx⟩
    exact ⟨x,G.positive h _ hx⟩

end Goal

/-- A is the candidate residual together with its witnesses. The guard
    may use both the residual and the predicates. Reachability is fixed by
    the source problem. Different branches can have different witnesses. -/
structure System (rank : S → Nat) (Arg : J → Type) (B R A : Type) where
  valid : A → Prop
  guard : B → A → State rank Arg → R → Prop
  live : B → Prop
  head : B → A → Goal rank Arg R

namespace System
variable (D : System rank Arg B R A)

def Check (premise conclusion : State rank Arg) (a : A) :=
  D.valid a ∧ ∀ b,
    (D.live b → ∃ r, D.guard b a premise r) ∧
      ∀ r, D.guard b a premise r → (D.head b a).holds conclusion r

def Solution (I : State rank Arg) (a : A) := D.Check I I a

def Advance (old new : State rank Arg) (a : A) :=
  Included new old ∧ D.Check new old a

theorem target_step {I old : State rank Arg} {a : A}
    (solution : D.Solution I a) (covered : Included I old) : D.Advance old I a :=
  ⟨covered,solution.1,fun b => ⟨(solution.2 b).1,fun r h =>
    (D.head b a).positive covered r ((solution.2 b).2 r h)⟩⟩

theorem stationary {I K : State rank Arg} {a : A}
    (step : D.Advance I K a) (same : I = K) : D.Solution I a := by
  subst K; exact step.2

/-- There is always a successful path of length at most two if the
    current interpretation covers a solution. -/
theorem two_steps {I old : State rank Arg} {a : A}
    (solution : D.Solution I a) (covered : Included I old) :
    D.Advance old I a ∧ D.Advance I I a :=
  ⟨D.target_step solution covered,D.target_step solution (fun _ _ h => h)⟩

open Tuples

def interpret {X : J → Type} (p : (j : J) → Tuple rank (Arg j) (X j)) : State rank Arg :=
  fun j => Instance (p j)

variable {Vars : Nat → J → Type}
    (chain : (n : Nat) → (j : J) → Tuple rank (Arg j) (Vars n j))
    (js : List J) (coords : (j : J) → List (Arg j))

theorem strict_of_change (all : ∀ j, j ∈ js)
    {n : Nat} {a : A}
    (advance : D.Advance (interpret (chain n)) (interpret (chain (n+1))) a)
    (change : interpret (chain n) ≠ interpret (chain (n+1))) : Step js chain n := by
  refine ⟨fun j _ => advance.1 j,?_⟩
  apply Classical.byContradiction
  intro none
  apply change
  funext j t
  apply propext
  refine ⟨?_,advance.1 j t⟩
  intro old
  apply Classical.byContradiction
  intro miss
  exact none ⟨j,all j,advance.1 j,fun rev => miss (rev t old)⟩

noncomputable def budget {Z : J → Type} (target : (j : J) → Tuple rank (Arg j) (Z j)) :=
  sum js (fun j => measure (coords j) (target j)) - total js coords chain 0

/-- Every sequence of successful target-preserving choices reaches a
    stationary solution within the rank budget plus the final check.
    No interpolant or search order is assumed. -/
theorem finite {Z : J → Type} (target : (j : J) → Tuple rank (Arg j) (Z j))
    (alphabet : Alphabet rank) (all : ∀ j, j ∈ js) (inputs : ∀ j x, x ∈ coords j)
    (residual : Nat → A)
    (advance : ∀ n, n ≤ budget chain js coords target →
      D.Advance (interpret (chain n)) (interpret (chain (n+1))) (residual n))
    (retained : ∀ n, n ≤ budget chain js coords target + 1 →
      Included (interpret target) (interpret (chain n))) :
    ∃ n, n ≤ budget chain js coords target ∧
      interpret (chain n) = interpret (chain (n+1)) ∧
      D.Solution (interpret (chain n)) (residual n) := by
  apply Classical.byContradiction
  intro none
  have steps (n : Nat) (le : n < budget chain js coords target + 1) : Step js chain n := by
    have bound : n ≤ budget chain js coords target := by omega
    have step := advance n bound
    apply D.strict_of_change chain js all step
    intro same
    exact none ⟨n,bound,same,D.stationary step same⟩
  have tooMany := covered_height js coords chain alphabet inputs target _ steps
    (fun j _ => retained _ (Nat.le_refl _) j)
  unfold budget at tooMany
  omega

end System
end JCA.Thesis.Iteration
