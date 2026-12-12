import JCA.OffsetRun.CoupledCover
import JCA.OffsetRun.Quartic

namespace JCA.OffsetRun.Coupled
variable {P Q : Type} {n m : Nat} {w : Fin n → P → Nat}

/-- In n coupled rows, put the first m translations at Y, the next
    m origins at Z, and use any spare rows for discarded ports. -/
def first (h : 2*m ≤ n) : Fin m → Fin n := Fin.castLE (by omega)

def second (h : 2*m ≤ n) (i : Fin m) : Fin n := ⟨m+i.val,by omega⟩

theorem project (h : 2*m ≤ n) (ok : Fits w) (f : Q → P) (tail : Fin n → Fin n → Nat)
    (all : ∀ i j, (∃ u, f u = j) ∨ ∃ x : Fin n, 2*m ≤ x.val ∧ w i j = tail i x) :
    Coverage.Covers (fun i j => w (first h i) (f j)) := by
  intro i z Z Y hit
  let put (x : Fin n) := if a : x.val < m then Y ⟨x.val,a⟩
    else if b : x.val < 2*m then Z ⟨x.val-m,by omega⟩ else z + tail (first h i) x
  have l (x) : put (first h x) = Y x := by simp [put,first,x.isLt]
  have r (x) : put (second h x) = Z x := by
    have small : m+x.val < 2*m := by omega
    simp [put,second,small,show ¬m+x.val < m by omega,Nat.add_sub_cancel_left]
  rw [← l i]
  apply ok (first h i) z put
  intro j
  rcases all (first h i) j with ⟨u,rfl⟩|⟨x,big,e⟩
  · rcases hit u with ⟨x,t⟩|⟨x,v,t⟩
    · exact .inl ⟨second h x,by rw [r]; exact t⟩
    · exact .inr ⟨first h x,f v,by rw [l]; exact t⟩
  · left
    refine ⟨x,?_⟩
    simp only [put,dif_neg (show ¬x.val < m by omega),dif_neg (Nat.not_lt.mpr big),e]

theorem half (h : 2*m ≤ n) (ok : Fits w) :
    Coverage.Covers (fun i => w (first h i)) :=
  project h ok id (fun _ _ => 0) (fun _ j => .inl ⟨j,rfl⟩)

theorem minimal (pos : 0 < n) {v : Fin n → Fin m → Nat}
    (positive : ∀ i j, 0 < v i j) (ok : Fits v) : n < m := by
  apply Nat.lt_of_not_ge
  intro le
  let i : Fin n := ⟨0,pos⟩
  let Y (x : Fin n) := if h : x.val < m then (v i ⟨x.val,h⟩ : Int) else 1
  have nonzero : 0 < Y i := by unfold Y; split; exact Int.ofNat_pos.mpr (positive ..); decide
  have e : 0 = Y i := by
    apply ok i 0 Y
    intro j
    exact .inl ⟨Fin.castLE le j,by simp [Y,j.isLt]⟩
  omega

open Offsets
def port (h : 2*m ≤ n) : Port m → Fin (n+1) := Fin.castLE (by unfold count; omega)

/-- At the minimum count the remaining independent family has
    exactly its own minimum count. Every spare row covers one omitted port. -/
theorem trim (h : 2*m ≤ n) {v : Fin n → Fin (n+1) → Nat} (ok : Fits v) :
    Coverage.Covers (fun i j => v (first h i) (port h j)) := by
  refine project h ok _ (fun i x => v i x.succ) ?_
  intro i j
  by_cases small : j.val < count m
  · exact .inl ⟨⟨j.val,small⟩,rfl⟩
  · unfold count at small
    let x : Fin n := ⟨j.val-1,by omega⟩
    have eq : x.succ = j := Fin.ext (by simp [x]; omega)
    exact .inr ⟨x,by simp [x]; omega,congrArg (v i) eq.symm⟩

end JCA.OffsetRun.Coupled
