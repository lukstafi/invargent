import JCA.Infinite.Coalgebra
import JCA.Infinite.Transfer

namespace JCA.Infinite.Counter

def rank (b : Bool) := if b then 2 else 0
abbrev T := Tree rank

def atom : T := .node false (fun i => nomatch i)
def pair (a b : T) : T := .node true (fun i => if i.val = 0 then a else b)

def clock : Nat → T
  | 0 => atom
  | n+1 => pair atom (clock n)

theorem clock_inj {n m} (h : clock n = clock m) : n = m := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => rfl
    | succ => cases (Tree.node.inj h).1
  | succ n ih =>
    cases m with
    | zero => cases (Tree.node.inj h).1
    | succ m =>
      have args := eq_of_heq (Tree.node.inj h).2
      exact congrArg Nat.succ (ih (congrFun args ⟨1,by decide⟩))

/-- The left state emits an infinite sequence of clocks. The right
    state emits one unary clock using the same binary constructor. -/
def δ : Nat ⊕ Nat → Σ b, Fin (rank b) → Nat ⊕ Nat
  | .inl n => ⟨true,fun i => if i.val = 0 then .inr n else .inl (n+1)⟩
  | .inr 0 => ⟨false,fun i => nomatch i⟩
  | .inr (n+1) => ⟨true,fun i => if i.val = 0 then .inr 0 else .inr n⟩

def stream (n : Nat) := Tree.coiter δ (.inl n)

theorem readclock (n : Nat) : Tree.coiter δ (.inr n) = clock n := by
  induction n with
  | zero =>
    rw [Tree.unfold_coiter,clock,atom]
    apply congrArg; funext i; exact nomatch i
  | succ n ih =>
    have start : Tree.coiter δ (.inr 0) = atom := by
      rw [Tree.unfold_coiter,atom]
      apply congrArg; funext i; exact nomatch i
    rw [Tree.unfold_coiter,clock,pair]
    apply congrArg
    funext i
    simp only [δ]
    split
    · exact start
    · exact ih

theorem unroll (n) : stream n = pair (clock n) (stream (n+1)) := by
  rw [stream,Tree.unfold_coiter,pair]
  apply congrArg
  funext i
  simp only [δ]
  split
  · exact readclock n
  · rfl

private theorem missing (xs : List T) : ∃ n, ∀ k ≥ n, clock k ∉ xs := by
  classical
  induction xs with
  | nil => exact ⟨0,by simp⟩
  | cons a xs ih =>
    obtain ⟨n,h⟩ := ih
    by_cases occurs : ∃ d, clock d = a
    · obtain ⟨d,rfl⟩ := occurs
      refine ⟨n+d+1,?_⟩
      intro k le mem
      rcases List.mem_cons.mp mem with eq | tail
      · have := clock_inj eq; omega
      · exact h k (by omega) tail
    · refine ⟨n,?_⟩
      intro k le mem
      exact (List.mem_cons.mp mem).elim (fun eq => occurs ⟨k,eq⟩) (h k le)

/-- The new domain is strictly larger even over one constant and one
    binary constructor. A rational list cannot have all these clocks. -/
theorem nonregular : ¬ ∃ z, stream 0 = Tree.lift z := by
  rw [Tree.rational_iff]
  rintro ⟨xs,root,closed⟩
  have all (n) : stream n ∈ xs := by
    induction n with
    | zero => exact root
    | succ n ih =>
      rw [unroll] at ih
      exact closed _ _ ih ⟨1,by decide⟩
  obtain ⟨n,late⟩ := missing xs
  have head := all n
  rw [unroll] at head
  exact late n (Nat.le_refl _) (closed _ _ head ⟨0,by decide⟩)

/-- Yet any one finite list of equation tests on this particular
    stream can be answered by a rational tree. -/
theorem finite_tests (E : Constraint rank Unit) :
    ∃ z, Agrees (fun _ => stream 0) E (fun _ => z) := by
  obtain ⟨θ,eq⟩ := rational_witness (fun _ => stream 0) E
  exact ⟨θ (),eq⟩

end JCA.Infinite.Counter

namespace JCA.Infinite.Counter

def syntaxClock : Nat → Pattern rank Nat
  | 0 => .node false (fun i => nomatch i)
  | n+1 => .node true (fun i => if i.val = 0 then .node false (fun j => nomatch j)
      else syntaxClock n)

def equation (n : Nat) : Eqn rank Nat :=
  ⟨.hole n, .node true (fun i => if i.val = 0 then syntaxClock n else .hole (n+1))⟩

private theorem syntax_eval (θ : Nat → T) (n : Nat) : eval θ (syntaxClock n) = clock n := by
  induction n with
  | zero =>
    rw [syntaxClock,eval,clock,atom]; congr 1; funext i; exact nomatch i
  | succ n ih =>
    rw [syntaxClock,eval,clock,pair]
    congr 1; funext i
    split
    · rw [eval,atom]; congr 1; funext j; exact nomatch j
    · exact ih

theorem equation_iff (θ : Nat → T) (n : Nat) :
    eval θ (equation n).lhs = eval θ (equation n).rhs ↔
      θ n = pair (clock n) (θ (n+1)) := by
  have value : eval θ (equation n).rhs = pair (clock n) (θ (n+1)) := by
    unfold equation
    rw [eval,pair]
    congr 1
    funext i
    split
    · exact syntax_eval θ n
    · rfl
  rw [value]
  rfl

/-- Finiteness of the equation system matters. The whole sequence
    has a solution, while no rational valuation solves all equations. -/
theorem countable_gap :
    (∃ θ, ∀ n, eval θ (equation n).lhs = eval θ (equation n).rhs) ∧
    ¬ ∃ η, ∀ n, Rational.eval η (equation n).lhs = Rational.eval η (equation n).rhs := by
  refine ⟨⟨stream,fun n => (equation_iff _ n).mpr (unroll n)⟩,?_⟩
  rintro ⟨η,h⟩
  let θ := fun n => Tree.lift (η n)
  have run (n : Nat) : θ n = pair (clock n) (θ (n+1)) := by
    apply (equation_iff θ n).mp
    unfold θ
    rw [← lift_eval,← lift_eval,h]
  have same (n : Nat) : stream n = θ n := by
    apply Tree.ext
    intro p
    induction p generalizing n with
    | nil => rw [unroll,run]; rfl
    | cons j p ih =>
      rw [unroll,run]
      simp only [pair,Tree.node,Rational.layer]
      split
      · split
        · rfl
        · exact ih _
      · rfl
  exact nonregular ⟨η 0,same 0⟩

theorem finite_subfamily (ns : List Nat) :
    ∃ η, Rational.Holds (ns.map equation) η := by
  obtain ⟨η,h⟩ := rational_witness stream (ns.map equation)
  refine ⟨η,h.holds.mp ?_⟩
  intro e mem
  obtain ⟨n,_,rfl⟩ := List.mem_map.mp mem
  exact (equation_iff _ n).mpr (unroll n)

end JCA.Infinite.Counter
