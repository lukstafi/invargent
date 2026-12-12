import JCA.Constants.Base

namespace JCA.Constants
open Pattern Colouring

variable {S : Type} {rank : S → Nat} {n m k : Nat}

abbrev Names (k n : Nat) := Fin (k+n)

def palette (n : Nat) (i : Fin k) : Names k n := i.castAdd n
def vertex (k : Nat) (v : Fin n) : Names k n := v.natAdd k

theorem palette_before (i : Fin k) (v : Fin n) : palette n i < vertex k v := by
  simp [palette,vertex,Fin.lt_def]; omega

inductive Row (m : Nat) where
  | vertices
  | colours
  | edge (e : Fin m)
deriving DecidableEq

def rows (m : Nat) : List (Row m) :=
  .vertices :: .colours :: (indices m).map Row.edge

@[simp] theorem mem_rows (i : Row m) : i ∈ rows m := by
  cases i <;> simp [rows]

def Proper (G : Graph n m) (c : Fin n → Fin k) :=
  ∀ e, c (G.src e) ≠ c (G.dst e)

def Uses (G : Graph n m) (k : Nat) := ∃ c : Fin n → Fin k, Proper G c

theorem three (G : Graph n m) : Uses G 3 ↔ G.Colourable := Iff.rfl

def pin {X : Type} (t : Tree rank) (x : X) : Eqn rank X := ⟨.hole x, lift t⟩

namespace Pair
variable (K : Pair rank) (G : Graph n m)

def D (k : Nat) : Row m → Constraint rank (Names k n)
  | .vertices => (indices n).map fun v => pin K.dark (vertex k v)
  | .colours => (indices k).map fun i => pin K.light (palette n i)
  | .edge e => [pin K.light (vertex k (G.src e)),pin K.dark (vertex k (G.dst e))]

def C (k : Nat) (n : Nat) : Row m → Constraint rank (Names k n)
  | .colours => (indices n).map fun v => pin K.light (vertex k v)
  | _ => []

variable (g : Names k n → Tree rank)

@[simp] theorem vertices : Holds (K.D G k .vertices) g ↔
    ∀ v, g (vertex k v) = K.dark := by simp [D,Holds,pin,eval]

@[simp] theorem colours : Holds (K.D G k .colours) g ↔
    ∀ i, g (palette n i) = K.light := by simp [D,Holds,pin,eval]

@[simp] theorem edge (e : Fin m) : Holds (K.D G k (.edge e)) g ↔
    g (vertex k (G.src e)) = K.light ∧ g (vertex k (G.dst e)) = K.dark := by
  simp [D,Holds,pin,eval]

@[simp] theorem all_light : Holds (K.C k n (Row.colours (m := m))) g ↔
    ∀ v, g (vertex k v) = K.light := by simp [C,Holds,pin,eval]

end Pair
end JCA.Constants
