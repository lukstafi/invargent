import JCA.Arithmetic.Orbit

namespace JCA.Arithmetic

/-- A half-plane after clearing the denominators of its coefficients. -/
structure Row where
  a : Int
  b : Int
  c : Int
deriving DecidableEq

def Row.slack (r : Row) (d z x : Int) := r.a*z + r.b*x + r.c*d

def Admits (rs : List Row) : Public := fun d z x => ∀ r ∈ rs, 0 ≤ r.slack d z x

variable {rs : List Row} {N j k l : Nat} {r : Row}

theorem Row.scale (r : Row) (d z x t : Int) :
    r.slack (t*d) (t*z) (t*x) = t * r.slack d z x := by
  simp only [slack, Int.mul_add, Int.mul_left_comm, Int.mul_assoc, Int.mul_comm]

theorem admits_scale (rs : List Row) (d z x : Int) {t : Int} (pos : 0 < t) :
    Admits rs (t*d) (t*z) (t*x) ↔ Admits rs d z x := by
  unfold Admits
  simp only [Row.scale]
  constructor
  · intro h r mem
    apply Int.le_of_mul_le_mul_left _ pos
    simpa using h r mem
  · exact fun h r mem => Int.mul_nonneg (by omega) (h r mem)

/-- Only rows with positive x coefficient can prevent a downward move. -/
def Row.Hit (r : Row) (j : Nat) :=
  0 < r.b ∧ r.slack 1 j ((j : Int)*j) = 0

private theorem big_denominator (rs : List Row) : ∃ d : Int, 0 < d ∧ ∀ r ∈ rs, r.b ≤ d := by
  induction rs with
  | nil => exact ⟨1, by decide, by simp⟩
  | cons r rs ih =>
    obtain ⟨d,pos,large⟩ := ih
    refine ⟨d + r.b.natAbs, by omega, ?_⟩
    intro t mem
    rcases List.mem_cons.mp mem with rfl | rest
    · omega
    · have := large t rest
      omega

theorem Row.perturb (r : Row) (j : Nat) (d : Int) :
    r.slack d (d*j) (d*(j*j) - 1) = d * r.slack 1 j ((j : Int)*j) - r.b := by
  rw [← Row.scale]
  simp only [slack, Int.mul_one, Int.mul_sub]
  omega

/-- At step j the perturbed point has guard numerator −1. Increasing
    the common denominator makes the perturbation as small as needed. -/
theorem contact_hit (t : Typing (Admits rs)) (caller : Covers (Admits rs) N) (le : j ≤ N) :
    ∃ r ∈ rs, r.Hit j := by
  apply Classical.byContradiction
  intro none
  obtain ⟨d,pos,large⟩ := big_denominator rs
  have contact := t.contacts caller le
  have perturbed : Admits rs d (d*j) (d*(j*j) - 1) := by
    intro r mem
    rw [Row.perturb]
    have here := contact r mem
    by_cases gt : 0 < r.b
    · have nz : r.slack 1 j ((j : Int)*j) ≠ 0 := fun eq => none ⟨r,mem,gt,eq⟩
      have largeSlack := Int.mul_le_mul_of_nonneg_left
        (show 1 ≤ r.slack 1 j ((j : Int)*j) by omega) (Int.le_of_lt pos)
      rw [Int.mul_one] at largeSlack
      have := large r mem
      omega
    · have := Int.mul_nonneg (Int.le_of_lt pos) here
      omega
  have bad := t.safe pos perturbed j
  simp only [advance, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] at bad
  omega

theorem Row.slope (hit : r.Hit j) (hit' : r.Hit k) (ne : j ≠ k) :
    r.a + r.b * ((j : Int) + k) = 0 := by
  have fact : ((j : Int)-k) * (r.a + r.b * ((j : Int)+k)) =
      r.slack 1 j ((j : Int)*j) - r.slack 1 k ((k : Int)*k) := by
    simp only [slack, Int.mul_add, Int.add_mul, Int.sub_mul, Int.mul_sub, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    omega
  rw [hit.2,hit'.2,Int.sub_self] at fact
  exact (Int.mul_eq_zero.mp fact).resolve_left (by omega)

theorem Row.at_most_two (a : r.Hit j) (b : r.Hit k) (c : r.Hit l)
    (jk : j ≠ k) (jl : j ≠ l) : k = l := by
  have left := Row.slope a b jk
  have right := Row.slope a c jl
  have eq : r.b * ((j : Int)+k) = r.b * ((j : Int)+l) := by omega
  have := Int.le_of_mul_le_mul_left (show r.b * ((j : Int)+k) ≤ r.b * ((j : Int)+l) by omega) a.1
  have := Int.le_of_mul_le_mul_left (show r.b * ((j : Int)+l) ≤ r.b * ((j : Int)+k) by omega) a.1
  omega

private theorem count_hits (r : Row) {js : List Nat} (nd : js.Nodup)
    (all : ∀ j ∈ js, r.Hit j) : js.length ≤ 2 := by
  match js with
  | [] | [_] | [_,_] => simp
  | j::k::l::tail =>
    simp only [List.nodup_cons,List.mem_cons,not_or] at nd
    have eq := Row.at_most_two (all j (by simp)) (all k (by simp))
      (all l (by simp)) nd.1.1 nd.1.2.1
    exact (nd.2.1.1 eq).elim

private theorem partition_length (p : Nat → Bool) (js : List Nat) :
    (js.filter p).length + (js.filter (fun j => !p j)).length = js.length := by
  induction js with
  | nil => rfl
  | cons x xs ih => cases hx : p x <;> simp [hx] <;> omega

theorem count_contacts (rs : List Row) {js : List Nat} (nd : js.Nodup)
    (all : ∀ j ∈ js, ∃ r ∈ rs, r.Hit j) : js.length ≤ 2*rs.length := by
  classical
  induction rs generalizing js with
  | nil =>
    cases js with
    | nil => simp
    | cons j js => simpa using all j (by simp)
  | cons r rs ih =>
    let p := fun j => decide (r.Hit j)
    have hits : (js.filter p).length ≤ 2 := by
      apply count_hits r (List.filter_sublist.nodup nd)
      intro j mem
      exact of_decide_eq_true (List.mem_filter.mp mem).2
    have rest : (js.filter (fun j => !p j)).length ≤ 2*rs.length := by
      apply ih (List.filter_sublist.nodup nd)
      intro j mem
      obtain ⟨here,miss⟩ := List.mem_filter.mp mem
      obtain ⟨s,inRows,h⟩ := all j here
      rcases List.mem_cons.mp inRows with rfl | tail
      · simp [p,h] at miss
      · exact ⟨s,tail,h⟩
    have := partition_length p js
    rw [List.length_cons]
    omega

/-- Every list of public inequalities that types the one caller has
    at least ⌈(N+1)/2⌉ rows. It may discard other safe callers. -/
theorem public_lower (t : Typing (Admits rs)) (caller : Covers (Admits rs) N) :
    (N+2)/2 ≤ rs.length := by
  have bound := count_contacts rs (List.nodup_range (n := N+1))
    (fun _ mem => contact_hit t caller (Nat.le_of_lt_succ (List.mem_range.mp mem)))
  rw [List.length_range] at bound
  omega

def tangent (k : Nat) : Row := ⟨-(k : Int) - k, 1, (k : Int)*k⟩

def publicRows (N : Nat) : List Row :=
  ⟨-1,0,N⟩ :: (List.range (N+1)).map tangent

theorem public_size (N : Nat) : (publicRows N).length = N+2 := by
  simp [publicRows]

theorem tangent_slack (k : Nat) (d z x : Int) : (tangent k).slack d z x = advance d z x k := by
  simp only [tangent, Row.slack, advance, Int.one_mul, Int.sub_mul, Int.neg_mul]
  omega

theorem public_exact (N : Nat) : Admits (publicRows N) = Capped N := by
  funext d z x
  apply propext
  simp only [Admits, publicRows, List.forall_mem_cons, List.forall_mem_map, List.mem_range,
    Nat.lt_succ_iff, tangent_slack, Capped, Horizon]
  apply and_congr_left
  intro _
  simp only [Row.slack, Int.neg_mul, Int.one_mul, Int.zero_mul]
  omega

theorem no_greatest (t : Typing (Admits rs)) :
    ∃ qs, Typing (Admits qs) ∧ ∃ d z x, 0 < d ∧ Admits qs d z x ∧ ¬ Admits rs d z x := by
  let n := 2*rs.length
  refine ⟨publicRows n, public_exact n ▸ capped_typing n, 1,n,(n : Int)*n,by decide,?_,?_⟩
  · rw [public_exact]
    exact capped_covers n
  · intro caller
    have bound := public_lower (N := n) t caller
    unfold n at bound
    omega

theorem public_1024 (t : Typing (Admits rs)) (caller : Covers (Admits rs) 1024) :
    513 ≤ rs.length := public_lower t caller

end JCA.Arithmetic
