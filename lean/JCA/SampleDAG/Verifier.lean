import JCA.SampleDAG.Budget

namespace JCA.SampleDAG
open LinearExamples
open DAG (Mask Problem universal)

variable {S X : Type} {rank : S → Nat} {n m k w r : Nat}

def massRun : (rows : List (Sample rank n)) → DAG.Run (mass rows) (rows.length+1)
  | [] => DAG.Run.unit 0
  | e :: es =>
    let t := massRun es
    ⟨e.size + t.result,t.ticks+1,congrArg (e.size + ·) t.correct,Nat.succ_le_succ t.bound⟩

variable [DecidableEq S] (arity : ∀ g, rank g ≤ r)
    (u : Mask n) (Q : Problem rank n w) (rows : List (Sample rank n)) (B : Scheme rank n m k)

/-- Reject a candidate with the wrong parameter count or too many
    gates before traversing its table. -/
def verify (r : Nat) (u : Mask n) (Q : Problem rank n w)
    (rows : List (Sample rank n)) (B : Scheme rank n m k) :=
  let v := mass rows
  if m = n+v ∧ k ≤ bound n w v r then check u Q rows B else false

theorem verify_iff :
    verify r u Q rows B ↔ m = n + mass rows ∧ k ≤ bound n w (mass rows) r ∧ check u Q rows B := by
  simp [verify,and_assoc]

def verifyRun : DAG.Run (verify r u Q rows B)
    (budget n w Q.assumptions.length Q.goals.length rows.length (mass rows) r) :=
  let scan := massRun rows
  if h : m = n + scan.result ∧ k ≤ bound n w scan.result r then
    let t := run arity B u Q rows
    have le : k ≤ bound n w (mass rows) r := scan.correct ▸ h.2
    ⟨t.result,scan.ticks+64+t.ticks,by simp only [verify,← scan.correct,if_pos h,t.correct],
      Nat.add_le_add (Nat.add_le_add_right scan.bound _)
        (Nat.le_trans t.bound (work_mono (Nat.le_refl _) (Nat.le_refl _)
          (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) le (Nat.le_refl _)))⟩
  else
    ⟨false,scan.ticks+64,by simp only [verify,← scan.correct,if_neg h],
      Nat.le_trans (Nat.add_le_add_right scan.bound _) (Nat.le_add_right ..)⟩

def execute : Bool × Nat :=
  let t := verifyRun arity u Q rows B
  (t.result,t.ticks)

include arity in
theorem execute_ok :
    (execute arity u Q rows B).1 = verify r u Q rows B ∧
      (execute arity u Q rows B).2 ≤ polynomial (size Q rows r) :=
  ⟨(verifyRun arity u Q rows B).correct,
    Nat.le_trans (verifyRun arity u Q rows B).bound (budget_le Q rows r)⟩

/-- The header guard internalizes both dimensions of the existential
    witness. Oversized rejected tables satisfy the same work bound. -/
theorem admits_iff :
    Admits u Q rows r ↔
      ∃ m k, ∃ B : Scheme rank n m k, (execute arity u Q rows B).1 := by
  simp only [(execute_ok arity u Q rows _).1,verify_iff]
  constructor
  · rintro ⟨k,le,B,h⟩
    exact ⟨_,k,B,rfl,le,h⟩
  · rintro ⟨m,k,B,rfl,le,h⟩
    exact ⟨k,le,B,h⟩

end JCA.SampleDAG
