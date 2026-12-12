import JCA.DAG.MachineRun

namespace JCA.DAG
open Certificate

/-- A compositional upper bound. Evaluating a polynomial with
    nonnegative coefficients at one gives the sum of its coefficients. -/
private structure Growth (f : Nat → Nat) where
  degree : Nat
  le : ∀ l, f l ≤ f 1 * (l+1)^degree

private def constant (c : Nat) : Growth (fun _ => c) := ⟨0,by simp⟩
private def linear : Growth (fun l => l) := ⟨1,by simp⟩

variable {f g : Nat → Nat}

private theorem Growth.raise (a : Growth f) {d : Nat} (h : a.degree ≤ d) (l : Nat) :
    f l ≤ f 1 * (l+1)^d :=
  Nat.le_trans (a.le l) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos l) h))

private def plus (a : Growth f) (b : Growth g) : Growth (fun l => f l + g l) :=
  ⟨max a.degree b.degree,fun l => by
    rw [Nat.add_mul]
    exact Nat.add_le_add (a.raise (Nat.le_max_left ..) l) (b.raise (Nat.le_max_right ..) l)⟩

private def times (a : Growth f) (b : Growth g) : Growth (fun l => f l * g l) :=
  ⟨a.degree + b.degree,fun l => by
    rw [Nat.pow_add,Nat.mul_mul_mul_comm]
    exact Nat.mul_le_mul (a.le l) (b.le l)⟩

private def square (a : Growth f) : Growth (fun l => f l ^ 2) :=
  ⟨a.degree + a.degree,fun l => by simpa only [Nat.pow_two] using (times a a).le l⟩

private def inputSize : Growth (fun l => inputBits l l l l l l) := by
  simp only [inputBits,cellBits]
  repeat' first | exact linear | exact constant _ | apply plus | apply times

private def cap : Growth (fun l => certificateBound l l l) := by
  simp only [certificateBound,rebuildBound,inspectionsBound,depthBound]
  repeat' first | exact linear | exact constant _ | apply plus | apply times

private def payload : Growth bitPolynomial := by
  change Growth (fun l => bitPolynomial l)
  simp only [bitPolynomial,maxBits,cellBits]
  repeat' first | exact linear | exact constant _ | exact cap | apply plus | apply times

theorem node_degree (l : Nat) :
    certificateBound l l l ≤ certificateBound 1 1 1 * (l+1)^7 :=
  cap.le l

theorem bit_degree (l : Nat) : bitPolynomial l ≤ bitPolynomial 1 * (l+1)^15 :=
  payload.le l

theorem input_degree (q n m d c r : Nat) :
    inputBits q n m d c r ≤ inputBits 1 1 1 1 1 1 * (q+n+m+d+c+r+1)^3 := by
  refine Nat.le_trans ?_ (inputSize.le (q+n+m+d+c+r))
  simp only [inputBits,cellBits]
  repeat' first | omega | apply Nat.add_le_add | apply Nat.mul_le_mul

private def one := constant 1

private def scan (s : Growth f) (b : Growth g) : Growth (fun l => scanCost (f l) (g l)) :=
  plus (times s (plus b one)) one

private def chain (p : Growth f) (q : Growth g) : Growth (fun l => chainCost (f l) (g l)) :=
  plus (plus p q) one

private def gate (b : Growth f) : Growth (fun l => gateCost l (f l)) :=
  plus (scan linear b) one

private def closure (s : Growth f) (b : Growth g) : Growth (fun l => closeCost (f l) (g l)) :=
  let probe := scan s one
  let step := scan s (chain probe b)
  plus (times s (plus step (plus probe one))) one

private def graphBudget : Growth workPolynomial :=
  let s := plus linear cap
  let pairs := square s
  let probe := scan pairs one
  let start := chain (chain one (scan linear one)) probe
  let bridge := scan pairs (plus probe one)
  let rule := chain (chain (chain start bridge) (gate probe)) (scan pairs (gate one))
  let equality := closure pairs rule
  let ready := scan pairs (gate (scan s one))
  let legal := chain (scan pairs one) (plus (closure s ready) (scan s (scan s one)))
  let verify := plus equality (chain legal (scan linear probe))
  let root := chain (closure cap (gate (scan cap one))) (scan cap one)
  chain (scan linear root) verify

private def budget : Growth totalPolynomial :=
  let s := plus linear cap
  let setup := plus (plus (plus (plus linear (times linear cap)) s) (square s)) linear
  let guard := plus payload one
  let witness := plus (times (constant Reader.witnessRate) guard) one
  let pass := plus witness (plus (plus setup linear) graphBudget)
  let read := plus (times (constant Reader.sourceRate) (plus linear one)) one
  plus read (plus (plus guard one) pass)

theorem work_degree (l : Nat) : totalPolynomial l ≤ totalPolynomial 1 * (l+1)^56 :=
  budget.le l

/-- Coarse single-power bounds in the bit length of the instance plus
    the two signature parameters. These exponents allow the signature
    and arity to vary as well. -/
theorem explicit_bounds {q r : Nat} {rank : Fin q → Nat}
    (A : Alphabet rank) (arity : ∀ g, rank g ≤ r) (s : Bits) :
    let l := q + r + s.length
    (∀ w, (execute arity s w).2 ≤ totalPolynomial 1 * (l+1)^56) ∧
    (Language rank s ↔ ∃ w : Bits, w.length ≤ bitPolynomial 1 * (l+1)^15 ∧
      (execute arity s w).1) := by
  intro l
  obtain ⟨bound,answer⟩ := polynomial_verifier A arity s
  refine ⟨fun w => Nat.le_trans (bound w).2 (work_degree l),?_,?_⟩
  · intro yes
    obtain ⟨w,h,pass⟩ := answer.mp yes
    exact ⟨w,Nat.le_trans h (bit_degree l),pass⟩
  · rintro ⟨w,_,pass⟩
    exact (language_iff A arity s).mpr ⟨w,
      machine_size arity ((bound w).1 ▸ pass),(bound w).1 ▸ pass⟩

end JCA.DAG
