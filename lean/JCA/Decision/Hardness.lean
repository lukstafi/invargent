import JCA.Decision.Examples
import JCA.Decision.Raw
import JCA.Certificate.Small

namespace JCA.Decision.Hardness
open Pattern Certificate

/-- One universal coordinate followed by k existential outputs. -/
def prefixOne {k : Nat} (i : Fin (k + 1)) : Prop := i.val = 0

instance {k : Nat} : DecidablePred (prefixOne (k := k)) :=
  fun i => inferInstanceAs (Decidable (i.val = 0))

theorem prefixOne_threeBlock {k : Nat} : Active.ThreeBlock (prefixOne (k := k)) := by
  intro i hi
  right
  intro x hx
  show x.val < i.val
  have : x.val = 0 := hx
  have : i.val ≠ 0 := hi
  omega

theorem empty_inputOnly {S : Type} {rank : S → Nat} {n : Nat} (U : Fin n → Prop) :
    InputOnly (Active.Source U) ([] : Constraint rank (Fin n)) :=
  fun _ h => by cases h

/-- Embed a constraint on k unknowns into the output coordinates of
    prefixOne so the universal coordinate 0 is unused by construction. -/
def shiftC {S : Type} {rank : S → Nat} {k : Nat}
    (E : Constraint rank (Fin k)) : Constraint rank (Fin (k + 1)) :=
  E.map (Eqn.map fun j => hole j.succ)

/-- Conclusion-side reduction for FSCD prop:three-block (1). With an empty
    premise and one unused universal input, answer existence is equivalent
    to satisfiability (equivalently unifiability by Unification.satisfiable_iff). -/
theorem true_premise_iff {S : Type} {rank : S → Nat} {k : Nat}
    (A : Alphabet rank) (E : Constraint rank (Fin k)) :
    HasPrefixAnswer (prefixOne (k := k)) (fun _ : Unit => []) (fun _ => shiftC E) ↔
      ∃ θ, Holds E θ := by
  rw [good_iff A]
  constructor
  · rintro ⟨B, η, ok⟩
    have hit := ok.relevance η (fun _ h => by cases h)
    refine ⟨fun j => (B j.succ).eval η, ?_⟩
    intro e mem
    have eq := hit (Eqn.map B (Eqn.map (fun j => hole j.succ) e))
      (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨e, mem, rfl⟩, rfl⟩)
    simpa only [Eqn.map, sub_sub, sub, eval_sub] using eq
  · rintro ⟨θ, sat⟩
    let B : Bodies rank (k + 1) := Fin.cases (hole 0) (fun j => lift (θ j))
    have scope : Strategy (prefixOne (k := k)) B := by
      constructor
      · intro i hi
        have eq : i = 0 := Fin.ext hi
        subst eq
        rfl
      · intro j hj i occ
        refine Fin.cases (fun h => (h rfl).elim) (fun m _ occ => ?_) j hj occ
        exact (no_lift (θ m) i occ).elim
    refine ⟨B, fun _ => A.base, ⟨scope, (fun _ h => by cases h), ?_⟩⟩
    intro ρ _ e mem
    obtain ⟨e', mem', rfl⟩ := List.mem_map.mp mem
    obtain ⟨e0, mem0, rfl⟩ := List.mem_map.mp mem'
    have eval_shift (t : Pattern rank (Fin k)) :
        ((t.sub fun j => hole j.succ).sub B).eval ρ = t.eval θ := by
      rw [sub_sub, eval_sub]
      congr 1
      funext j
      simp [B, sub, eval_lift]
    simpa only [Eqn.map, eval_shift] using sat e0 mem0

namespace Controls
open JCA.Decision.Controls
open JCA.Decision.Syntax.Demo
open JCA.Decision.Syntax.Expr

theorem prefixOne_eq_moves {k : Nat} :
    prefixOne (k := k) = moves ([0] : List (Fin (k + 1))) := by
  funext i
  simp [prefixOne, moves, Fin.ext_iff]

def satE : Constraint rank (Fin 2) :=
  [⟨hole 0, pair (hole 1) (hole 1)⟩, ⟨hole 1, zero⟩]

def satC : Constraint rank (Fin 3) := shiftC satE

theorem sat_answer :
    HasPrefixAnswer (prefixOne (k := 2)) (fun _ : Unit => []) (fun _ => satC) := by
  unfold satC
  rw [true_premise_iff alphabet]
  refine ⟨fun i => if i.val = 0 then .node true (fun _ => .node false Fin.elim0)
    else .node false Fin.elim0, ?_⟩
  intro e mem
  rcases List.mem_cons.mp mem with rfl | mem
  · simp [pair, eval]
  · rcases List.mem_cons.mp mem with rfl | mem
    · simp [zero, eval]
      funext j; exact j.elim0
    · cases mem

example : (Active.two (moves [0]) alphabet.base [] satC).isSome = true := by decide

def satProblem : Syntax.Problem :=
  ⟨[0, 2], [true, false, false], [], [(var 1, f (var 2) (var 2)), (var 2, a)]⟩

example : satProblem.solve = .answer [(var 1, f a a), (var 2, a)] := by
  simp [Syntax.Problem.solve, satProblem, a, f, Syntax.readRow, Syntax.read,
    Syntax.Problem.rank, Active.assemble]
  rfl

/-- Four distinct written subterms (y, z, a, f(z,z)) give m = 4 and K = 122015. -/
theorem sat_written_nodes :
    (Decision.written ([] : Constraint rank (Fin 3)) satC).nodes.length = 4 := by
  decide

theorem sat_certificate_bound :
    certificateBound 3 (Decision.written ([] : Constraint rank (Fin 3)) satC).nodes.length 2 =
      122015 := by
  decide

/-- The positive instance admits a three-node shared strategy graph. -/
theorem sat_small_strategy :
    Small (Fin.cases (hole 0) (fun j : Fin 2 =>
      if j.val = 0 then pair zero zero else zero) : Bodies rank 3) 3 := by
  refine ⟨[hole 0, zero, pair zero zero], ?_, ?_, Nat.le_refl 3⟩
  · intro g args mem i
    rcases List.mem_cons.mp mem with h | mem
    · cases h
    · rcases List.mem_cons.mp mem with h | mem
      · cases h; exact i.elim0
      · rcases List.mem_cons.mp mem with h | mem
        · cases h
          have : (if i.val = 0 then (zero : Term rank 3) else zero) = zero := by split <;> rfl
          dsimp only
          rw [this]
          exact .tail _ (.head _)
        · cases mem
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact .head _
    · by_cases h : j.val = 0
      · simp [h]
      · simp [h]

def clashE : Constraint rank (Fin 2) :=
  [⟨hole 0, pair (hole 1) (hole 1)⟩, ⟨hole 0, zero⟩]

def clashC : Constraint rank (Fin 3) := shiftC clashE

theorem clash_no_answer :
    ¬ HasPrefixAnswer (prefixOne (k := 2)) (fun _ : Unit => []) (fun _ => clashC) := by
  unfold clashC
  rw [true_premise_iff alphabet]
  rintro ⟨θ, sat⟩
  have h1 := sat _ (.head _)
  have h2 := sat _ (.tail _ (.head _))
  have eq := h1.symm.trans h2
  cases eq

example : (Active.two (moves [0]) alphabet.base [] clashC).isSome = false := by decide

def clashProblem : Syntax.Problem :=
  ⟨[0, 2], [true, false, false], [], [(var 1, f (var 2) (var 2)), (var 1, a)]⟩

example : clashProblem.solve = .no := by
  simp [Syntax.Problem.solve, clashProblem, a, f, Syntax.readRow, Syntax.read,
    Syntax.Problem.rank, Active.assemble]
  rfl

def occursE : Constraint rank (Fin 1) :=
  [⟨hole 0, pair (hole 0) zero⟩]

def occursC : Constraint rank (Fin 2) := shiftC occursE

theorem occurs_no_answer :
    ¬ HasPrefixAnswer (prefixOne (k := 1)) (fun _ : Unit => []) (fun _ => occursC) := by
  unfold occursC
  rw [true_premise_iff alphabet]
  rintro ⟨θ, sat⟩
  have eq := sat _ (.head _)
  simp only [pair, eval] at eq
  have lt := Tree.smaller (g := true)
    (fun i : Fin 2 => ((if i.val = 0 then hole 0 else (zero : Term rank 1)).eval θ)) ⟨0, by decide⟩
  simp only [eval, ite_true] at lt
  have : (θ 0).nodes < (θ 0).nodes := by
    have eq' : θ 0 = Tree.node true (fun i : Fin 2 => (if i.val = 0 then hole 0 else (zero : Term rank 1)).eval θ) := eq
    rw [← eq'] at lt
    exact lt
  exact Nat.lt_irrefl _ this

example : (Active.two (moves [0]) alphabet.base [] occursC).isSome = false := by decide

def occursProblem : Syntax.Problem :=
  ⟨[0, 2], [true, false], [], [(var 1, f (var 1) a)]⟩

example : occursProblem.solve = .no := by
  simp [Syntax.Problem.solve, occursProblem, a, f, Syntax.readRow, Syntax.read,
    Syntax.Problem.rank, Active.assemble]
  rfl

def residE : Constraint rank (Fin 2) :=
  [⟨hole 0, pair (hole 1) (hole 1)⟩]

def residC : Constraint rank (Fin 3) := shiftC residE

theorem resid_answer :
    HasPrefixAnswer (prefixOne (k := 2)) (fun _ : Unit => []) (fun _ => residC) := by
  unfold residC
  rw [true_premise_iff alphabet]
  refine ⟨fun i => if i.val = 0 then .node true (fun _ => .node false Fin.elim0)
    else .node false Fin.elim0, ?_⟩
  intro e mem
  rcases List.mem_cons.mp mem with rfl | mem
  · simp [pair, eval]
  · cases mem

example : (Active.two (moves [0]) alphabet.base [] residC).isSome = true := by decide

def residProblem : Syntax.Problem :=
  ⟨[0, 2], [true, false, false], [], [(var 1, f (var 2) (var 2))]⟩

example : residProblem.solve = .answer [(var 1, f a a), (var 2, a)] := by
  simp [Syntax.Problem.solve, residProblem, a, f, Syntax.readRow, Syntax.read,
    Syntax.Problem.rank, Active.assemble]
  rfl

/-- Negative control: when the universal h occurs in C, unifiability of C
    no longer implies an answer. -/
def usedC : Constraint rank (Fin 2) := [⟨hole 0, zero⟩]

theorem used_unifiable : ∃ θ, Holds usedC θ := by
  refine ⟨fun _ => .node false Fin.elim0, ?_⟩
  intro e mem
  rcases List.mem_cons.mp mem with rfl | mem
  · simp only [zero, eval]
    congr 1; funext i; exact i.elim0
  · cases mem

theorem used_no_answer :
    ¬ HasPrefixAnswer (prefixOne (k := 1)) (fun _ : Unit => []) (fun _ => usedC) := by
  rw [prefixOne_eq_moves, ← correct]
  decide

example : (Active.two (moves [0]) alphabet.base [] usedC).isSome = false := by decide

def usedProblem : Syntax.Problem :=
  ⟨[0, 2], [true, false], [], [(var 0, a)]⟩

example : usedProblem.solve = .no := by
  simp [Syntax.Problem.solve, usedProblem, a, Syntax.readRow, Syntax.read,
    Syntax.Problem.rank, Active.assemble]
  rfl

end Controls
end JCA.Decision.Hardness
