import JCA.PairWords.Rows
import JCA.Offsets.Sidon

namespace JCA.PairWords
open Words Wire
open Groups (Port Ports width wide)
variable {A : Type} {m k n : Nat}

abbrev extent (m k : Nat) := m + k*4
abbrev Group (m k : Nat) := Fin (extent m k)

/-- One group per word name. Each gate has four further groups, for
    the left input, right input, output and a twin of the right input. -/
def base (k : Nat) (i : Fin m) : Group m k := Fin.castAdd (k*4) i

def cell (m : Nat) (j : Fin k) (r : Fin 4) : Group m k :=
  ⟨m+j.val*4+r.val,by unfold extent; omega⟩

theorem outside (i : Fin m) (j : Fin k) (r : Fin 4) : base k i ≠ cell m j r := by
  intro e
  have := congrArg Fin.val e
  simp [base,cell] at this
  omega

theorem cells {j j' : Fin k} {r r' : Fin 4} (eq : cell m j r = cell m j' r') :
    j = j' ∧ r = r' := by
  have := congrArg Fin.val eq
  simp only [cell] at this
  exact ⟨Fin.ext (by omega),Fin.ext (by omega)⟩

def blocks {X : Type} (d : Fin m → X) (c : Fin k → Fin 4 → X) (i : Group m k) : X :=
  if h : i.val < m then d ⟨i.val,h⟩
  else c ⟨(i.val-m)/4,by have := i.isLt; unfold extent at this; omega⟩
    ⟨(i.val-m)%4,by omega⟩

@[simp] theorem on_base {X : Type} (d : Fin m → X) (c : Fin k → Fin 4 → X) (x : Fin m) :
    blocks d c (base k x) = d x := by simp [blocks,base]

@[simp] theorem on_cell {X : Type} (d : Fin m → X) (c : Fin k → Fin 4 → X)
    (j : Fin k) (r : Fin 4) : blocks d c (cell m j r) = c j r := by
  rw [blocks,dif_neg (by simp [cell]; omega)]
  congr 1 <;> apply Fin.ext <;> simp only [cell] <;> omega

theorem cases_group (i : Group m k) :
    (∃ x, i = base k x) ∨ ∃ j r, i = cell m j r := by
  by_cases h : i.val < m
  · exact .inl ⟨⟨i.val,h⟩,rfl⟩
  · exact .inr ⟨⟨(i.val-m)/4,by have := i.isLt; unfold extent at this; omega⟩,
      ⟨(i.val-m)%4,by omega⟩,Fin.ext (by simp only [cell]; omega)⟩

def left : Gate A (Fin m) → Fin m
  | .unit x | .letter _ x _ | .copy x _ | .product x _ _ => x

def right : Gate A (Fin m) → Fin m
  | .unit x | .letter _ x _ | .copy x _ | .product _ x _ => x

def result : Gate A (Fin m) → Fin m
  | .unit x | .letter _ _ x | .copy _ x | .product _ _ x => x

def source (g : Gate A (Fin m)) (r : Fin 4) : Fin m :=
  if r = 0 then left g else if r = 2 then result g else right g

def home (gs : Fin k → Gate A (Fin m)) (j : Fin k) (r : Fin 4) := base k (source (gs j) r)

/-- The port at a base group is the address of the group it feeds. -/
def send (i x : Fin n) : Port i := ⟨x.val,by have := wide i; omega⟩

def second (i : Fin n) : Port i := ⟨1,by have := wide i; omega⟩

end JCA.PairWords
