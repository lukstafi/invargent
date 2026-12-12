import JCA.Constants.Machine

namespace JCA.Constants.Verifier
open DAG

/- Track powers of l+1 as the input grows from size one to size l.
   The generic DAG verifier uses a polynomial cap on the number of
   plan gates. Here the cap is linear, so we can use a smaller degree. -/
private structure Scale (f : Nat → Nat) where
  degree : Nat
  bound : ∀ l, f l ≤ f 1 * (l+1)^degree

namespace Scale
variable {f g : Nat → Nat}

private def fixed (x : Nat) : Scale (fun _ => x) := ⟨0,by simp⟩
private def input : Scale (fun l => l) := ⟨1,by simp⟩

private theorem higher (a : Scale f) {d} (h : a.degree ≤ d) (l : Nat) :
    f l ≤ f 1 * (l+1)^d :=
  Nat.le_trans (a.bound l) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) h))

private def add (a : Scale f) (b : Scale g) : Scale (fun l => f l + g l) :=
  ⟨max a.degree b.degree,fun l => by
    rw [Nat.add_mul]
    exact Nat.add_le_add (a.higher (Nat.le_max_left ..) l) (b.higher (Nat.le_max_right ..) l)⟩

private def mul (a : Scale f) (b : Scale g) : Scale (fun l => f l * g l) :=
  ⟨a.degree+b.degree,fun l => by
    rw [Nat.pow_add,Nat.mul_mul_mul_comm]
    exact Nat.mul_le_mul (a.bound l) (b.bound l)⟩

private def square (a : Scale f) : Scale (fun l => f l ^ 2) :=
  ⟨a.degree + a.degree,fun l => by simpa only [Nat.pow_two] using (mul a a).bound l⟩

private def one := fixed 1

private def scan (s : Scale f) (b : Scale g) : Scale (fun l => scanCost (f l) (g l)) :=
  add (mul s (add b one)) one

private def chain (p : Scale f) (q : Scale g) : Scale (fun l => chainCost (f l) (g l)) :=
  add (add p q) one

private def gate (b : Scale f) : Scale (fun l => gateCost 0 (f l)) :=
  add (scan (fixed 0) b) one

private def close (s : Scale f) (b : Scale g) : Scale (fun l => closeCost (f l) (g l)) :=
  let probe := scan s one
  let step := scan s (chain probe b)
  add (mul s (add step (add probe one))) one

private def single : Scale singleCost :=
  let i := input
  let s := add i i
  let pairs := square s
  let probe := scan pairs one
  let init := chain (chain one (scan i one)) probe
  let trans := scan pairs (add probe one)
  let rule := chain (chain (chain init trans) (gate probe)) (scan pairs (gate one))
  let equal := close pairs rule
  let ready := scan pairs (gate (scan s one))
  let legal := chain (scan pairs one) (add (close s ready) (scan s (scan s one)))
  let verify := add equal (chain legal (scan i probe))
  let root := chain (close i (gate (scan i one))) (scan i one)
  let setup := add (add (add (add (add i (mul i i)) s) (square s)) i) i
  add setup (chain (scan i root) verify)

private def overall : Scale polynomial :=
  let i := input
  let cell := add (add (add i i) (mul (fixed 0) i)) one
  let guard := add (add i (add (add i one) (add (mul i cell) (mul i i)))) one
  let checks := chain single (scan i single)
  let verify := add (add i i) (chain (scan i (fixed 3)) checks)
  let payload := add (add (mul (fixed witnessRate) guard) one) verify
  let source := add (mul (fixed queryRate) (add i one)) one
  add source (add (add guard one) payload)

end Scale

theorem work_degree (l : Nat) : polynomial l ≤ polynomial 1 * (l+1)^9 :=
  Scale.overall.bound l

theorem coefficient : polynomial 1 = 4310 := by decide

theorem explicit_bounds {q : Nat} {rank : Fin q → Nat}
    (only : ∀ s, rank s = 0) (A : Alphabet rank) (s : Bits) :
    (∀ w, (execute only s w).2 ≤ 4310 * (q+s.length+1)^9) ∧
    (Language rank s ↔ ∃ w : Bits,
      w.length ≤ 2*s.length*s.length + s.length*q + 3*s.length + 1 ∧ (execute only s w).1) := by
  obtain ⟨cost,ok⟩ := polynomial_verifier only A s
  rw [quadratic] at ok
  rw [← coefficient]
  exact ⟨fun w => Nat.le_trans (cost w).2 (work_degree _),ok⟩

end JCA.Constants.Verifier
