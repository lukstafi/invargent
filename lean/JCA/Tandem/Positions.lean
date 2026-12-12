import JCA.Tandem.Anchor
import JCA.LowerRun.Meter

namespace JCA.Tandem
open Words Pattern
variable {S : Type} {rank : S → Nat} {n : Nat}

abbrev Place (n : Nat) := Fin (3*n)

def z (i : Fin n) : Place n := ⟨i.val,by omega⟩
def h (i : Fin n) : Place n := ⟨n+2*i.val,by omega⟩
def y (i : Fin n) : Place n := ⟨n+2*i.val+1,by omega⟩

def input (j : Place n) := n ≤ j.val ∧ (j.val-n)%2 = 0
instance : DecidablePred (@input n) := fun j => inferInstanceAs (Decidable
  (n ≤ j.val ∧ (j.val-n)%2 = 0))

@[simp] theorem ih (i : Fin n) : input (h i) := by unfold input h; dsimp; omega
@[simp] theorem iz (i : Fin n) : ¬ input (z i) := by unfold input z; dsimp; omega
@[simp] theorem iy (i : Fin n) : ¬ input (y i) := by unfold input y; dsimp; omega

theorem places (j : Place n) : (∃ i, j = z i) ∨ (∃ i, j = h i) ∨ (∃ i, j = y i) := by
  by_cases e : j.val < n
  · exact .inl ⟨⟨_,e⟩,rfl⟩
  let i : Fin n := ⟨(j.val-n)/2,by omega⟩
  right
  by_cases d : (j.val-n)%2 = 0
  · left; exact ⟨i,Fin.ext (by simp only [h,i]; omega)⟩
  · right; exact ⟨i,Fin.ext (by simp only [y,i]; omega)⟩

def layout {T : Type} (Z H Y : Fin n → T) (j : Place n) :=
  if e : j.val < n then Z ⟨j.val,e⟩
  else
    let i : Fin n := ⟨(j.val-n)/2,by omega⟩
    if (j.val-n)%2 = 0 then H i else Y i

section
variable {T : Type} {Z H Y : Fin n → T}
@[simp] theorem layout_z (i : Fin n) : layout Z H Y (z i) = Z i := by
  simp [layout,z]
@[simp] theorem layout_h (i : Fin n) : layout Z H Y (h i) = H i := by
  simp only [layout,h]
  rw [dif_neg (by omega),if_pos (by omega)]
  exact congrArg H (Fin.ext (by dsimp; omega))
@[simp] theorem layout_y (i : Fin n) : layout Z H Y (y i) = Y i := by
  simp only [layout,y]
  rw [dif_neg (by omega),if_neg (by omega)]
  exact congrArg Y (Fin.ext (by dsimp; omega))
end

variable (s : Signature rank)

def demand (rank : S → Nat) (n : Nat) : Constraint rank (Place n) :=
  (LowerRun.indices n).map fun i => ⟨.hole (y i),.hole (z i)⟩

def result (n : Nat) : Constraint rank (Place n) :=
  (LowerRun.indices n).map fun i => ⟨.hole (h i),lift s.base⟩

theorem demand_iff (g : Place n → Tree rank) :
    Holds (demand rank n) g ↔ ∀ i, g (y i) = g (z i) := by
  simp [Holds,demand,Pattern.eval,LowerRun.covered]

theorem result_iff (g : Place n → Tree rank) :
    Holds (result s n) g ↔ ∀ i, g (h i) = s.base := by
  simp [Holds,result,Pattern.eval,LowerRun.covered]

def D (e : Constraint rank (Place n)) : Bool → Constraint rank (Place n)
  | false => demand rank n
  | true => e

def C (n : Nat) : Bool → Constraint rank (Place n)
  | false => result s n
  | true => []

end JCA.Tandem
