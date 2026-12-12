import InvarGenT.Linear.Boundary
import InvarGenT.Linear.Substitution

namespace InvarGenT.Linear.Presburger
open Indexed

def distinct {α : Type} [BEq α] : List α → List α
  | [] => []
  | x :: xs => if xs.contains x then distinct xs else x :: distinct xs

@[simp] theorem mem_distinct {α : Type} [BEq α] [LawfulBEq α] {x : α} (xs : List α) :
    x ∈ distinct xs ↔ x ∈ xs := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    rw [distinct]
    split
    · rename_i h
      rw [ih,List.mem_cons]
      exact ⟨Or.inr,fun h' => h'.elim (fun eq => eq ▸ List.contains_iff.mp h) id⟩
    · simp [ih]

def interval (n : Nat) : List Int :=
  0 :: (List.range n).flatMap (fun i => [(i+1 : Nat),-((i+1 : Nat) : Int)])

theorem mem_interval {k : Int} {n : Nat} (h : k.natAbs ≤ n) : k ∈ interval n := by
  simp [interval]
  by_cases zero : k = 0
  · exact Or.inl zero
  · exact Or.inr ⟨k.natAbs - 1,by omega,by omega⟩

/-- Solve r = k for x. Store the sign in the numerator. -/
def pivot (x : Name) (r : Row) (h : slope x r ≠ 0) (k : Int) : Candidate :=
  ⟨(slope x r).natAbs,Int.natAbs_ne_zero.mpr h,
    if slope x r < 0 then (rest x r).sub (.lit k) else (Row.lit k).sub (rest x r)⟩

theorem pivot_exact (x : Name) (r : Row) (h : slope x r ≠ 0) (ρ : Val) (z : Int) :
    (pivot x r h (r.eval (assign ρ x z))).Exact ρ z := by
  simp only [Candidate.Exact,pivot,separate]
  split
  · rename_i neg
    rw [Row.eval_sub,Row.eval_lit,show ((slope x r).natAbs : Int) = -slope x r by omega,
      Int.neg_mul]
    omega
  · rw [Row.eval_sub,Row.eval_lit,Int.natAbs_of_nonneg (by omega)]
    omega

namespace QF

def candidates (x : Name) (p : QF) : List Candidate :=
  (distinct (Row.var x :: p.tests)).flatMap fun r =>
    if h : slope x r ≠ 0 then
      (interval ((slope x r).natAbs * p.period)).map (pivot x r h)
    else []

theorem covers (p : QF) {ρ : Val} {x : Name} {z : Int} (h : p.Near ρ x z) :
    ∃ c ∈ p.candidates x, c.Exact ρ z := by
  obtain ⟨r,m,s,b⟩ := h
  refine ⟨_,List.mem_flatMap.mpr ⟨r,(mem_distinct _).mpr m,?_⟩,pivot_exact x r s ρ z⟩
  rw [dif_pos s]
  exact List.mem_map.mpr ⟨_,mem_interval b,rfl⟩

/-- Include divisibility predicates even though they contribute no
    inequality boundaries to `tests`. -/
def unused (x : Name) : QF → Bool
  | .bool _ => true
  | .ge r | .dvd _ r => slope x r == 0
  | .and p q | .or p q => unused x p && unused x q
  | .not p => unused x p

theorem unused_eval {x : Name} {p : QF} (h : p.unused x) (ρ : Val) (z : Int) :
    p.eval (assign ρ x z) = p.eval ρ := by
  have same : assign ρ x (ρ x) = ρ := by
    funext y
    by_cases e : y = x <;> simp [assign,e]
  induction p with
  | bool => rfl
  | ge r | dvd _ r =>
    have e := diff ρ x z (ρ x) r
    rw [same,show slope x r = 0 from eq_of_beq h,Int.zero_mul] at e
    simp [eval,Int.sub_eq_zero.mp e]
  | and p q ih jh | or p q ih jh =>
    obtain ⟨l,r⟩ := (Bool.and_eq_true ..).mp h
    simp [eval,ih l,jh r]
  | not p ih => rw [eval,eval,ih h]

/-- Eliminate x by a finite disjunction. The remaining variables
    stay symbolic throughout the calculation. -/
def project (x : Name) (p : QF) : QF :=
  if p.unused x then p else any (fun c => c.branch x p) (p.candidates x)

theorem project_iff (x : Name) (p : QF) (ρ : Val) :
    (p.project x).eval ρ ↔ ∃ z, p.eval (assign ρ x z) := by
  rw [project]
  split
  · rename_i h
    exact ⟨fun ok => ⟨0,by rw [unused_eval h]; exact ok⟩,
      fun ⟨z,hz⟩ => by rw [unused_eval h] at hz; exact hz⟩
  rw [eval_any]
  constructor
  · rintro ⟨c,_,ok⟩
    obtain ⟨z,_,hz⟩ := (c.branch_iff x ρ p).mp ok
    exact ⟨z,hz⟩
  · rintro ⟨z,hz⟩
    obtain ⟨w,hw,near⟩ := p.small z hz
    obtain ⟨c,m,e⟩ := p.covers near
    exact ⟨c,m,(c.branch_iff x ρ p).mpr ⟨w,e,hw⟩⟩

end QF
end InvarGenT.Linear.Presburger
