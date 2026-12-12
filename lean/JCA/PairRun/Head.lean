import JCA.PairRun.Power

namespace JCA.PairRun
open PairWords
open Words (Signature Letter Gate step)
open Groups (Port)
variable {S A : Type} {rank : S → Nat} {n m k : Nat}
    (s : Signature rank) (b : Letter rank) (gs : Fin k → Gate A (Fin m))

def span : Option (Key n) → Nat
  | some (.link _ t) => t
  | some (.gate j) => j
  | _ => 0

theorem span_le (i : Group m k) (t : Nat) :
    span (desc gs i t) ≤ max (extent m k) t := by
  rcases cases_group i with ⟨x,rfl⟩ | ⟨j,r,rfl⟩
  · simp [desc,span]; omega
  · have := (cell m j r).isLt
    simp only [desc,on_cell]
    split <;> split <;> simp only [span,extent] <;> unfold extent at this <;> omega

/-- Only ports zero and one may depart from the regular sequence. -/
theorem long (i : Group m k) (t : Nat) (h : 2 ≤ t) :
    desc gs i t = some (.link i t) := by
  rcases cases_group i with ⟨x,rfl⟩ | ⟨j,r,rfl⟩
  · simp [desc]
  · simp [desc,show t ≠ 0 by omega,show t ≠ 1 by omega]

def head (i : Fin n) : Option (Key n) → Term rank n
  | none => fields s.g (index (.rest i))
  | some a => Pattern.lift (value s b a)

theorem marker_eq (i : Group m k) (j : Port i) :
    number (marker s b gs i j) = ⟨var (.h i j),head s b i (desc gs i j.val)⟩ := by
  simp only [number,Eqn.map,marker,Pattern.sub]
  cases desc gs i j.val <;> simp [fields,head,Pattern.sub,var]
  rfl

def headRun (i : Fin n) (key : Option (Key n)) :
    DAG.Run (head s b i key) (6*n + 6*span key + 52) :=
  match key with
  | none => ⟨fields s.g (index (.rest i)),24,rfl,by omega⟩
  | some (.old a) =>
    let r := lowRun (X := Fin (count n)) s b a
    ⟨r.result,r.ticks+8,r.correct,by have := r.bound; omega⟩
  | some (.gate j) =>
    let r := specialRun (X := Fin (count n)) s b j
    ⟨r.result,r.ticks+8,r.correct,by have := r.bound; rw [span]; omega⟩
  | some (.link a t) =>
    let r := fixedRun (X := Fin (count n)) s b a t
    ⟨r.result,r.ticks+8,r.correct,by have := r.bound; rw [span]; omega⟩

/-- One descriptor query and at most two runs of length n. The gate
    table fed to this routine supports constant-time indexing. -/
def firstRun (i : Group m k) (t : Nat) (h : t ≤ 1) :
    DAG.Run (head s b i (desc gs i t)) (12*extent m k + 108) :=
  let r := headRun s b i (desc gs i t)
  ⟨r.result,r.ticks+56,r.correct,by have := r.bound; have := span_le gs i t; have := i.isLt; omega⟩

end JCA.PairRun
