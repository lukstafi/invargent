import JCA.RationalMGU
import JCA.Decision.Enumerate
import JCA.Instance.Enumeration

/- Finite labelled graphs with unrestricted cycles. Every helper used
   by the checker is executable. The full rosters may contain repeats. -/
namespace JCA.RationalSearch
open Rational Decision
variable {S V W : Type} {rank : S → Nat} {n : Nat}

abbrev Cover := Binary.Cover

def range (k : Nat) : Cover (Fin k) :=
  ⟨List.ofFn id,fun i => List.mem_ofFn.mpr ⟨i,rfl⟩⟩

def arrays (k : Nat) (xs : Cover V) : Cover (Fin k → V) where
  items := tuples k fun _ => xs.items
  complete _ := (mem_tuples _ _).mpr (fun _ => xs.complete _)

theorem recover [DecidableEq V] {xs : List V} {v : V} (m : v ∈ xs) :
    xs.get ⟨xs.idxOf v,List.idxOf_lt_length m⟩ = v := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    by_cases h : x = v
    · subst x; simp
    · have tail := (List.mem_cons.mp m).resolve_left (Ne.symm h)
      have ne : (x == v) = false := by simpa using h
      simpa [List.idxOf_cons,ne] using ih tail

/-- Read a function table by the first occurrence of the argument. -/
def tables [DecidableEq V] (vs : Cover V) (ws : Cover W) : Cover (V → W) where
  items := (arrays vs.items.length ws).items.map fun a x =>
    a ⟨vs.number x,vs.number_lt x⟩
  complete f := by
    let a := fun i => f (vs.items.get i)
    refine List.mem_map.mpr ⟨a,(arrays _ _).complete _,?_⟩
    funext x
    change f _ = _
    congr 1
    exact recover (vs.complete x)

abbrev Layer (rank : S → Nat) (n : Nat) := Σ f, Fin (rank f) → Fin n
abbrev Graph (rank : S → Nat) (n : Nat) := Fin n → Layer rank n

def layers (rank : S → Nat) (ss : Cover S) (n : Nat) : Cover (Layer rank n) where
  items := ss.items.flatMap fun f => (arrays (rank f) (range n)).items.map (Sigma.mk f)
  complete := by
    rintro ⟨f,a⟩
    exact List.mem_flatMap.mpr ⟨f,ss.complete _,List.mem_map.mpr
      ⟨a,(arrays _ _).complete _,rfl⟩⟩

def graphs (rank : S → Nat) (ss : Cover S) (n : Nat) : Cover (Graph rank n) :=
  arrays n (layers rank ss n)

def tree (δ : Graph rank n) : Fin n → Rational.Tree rank :=
  Rational.Tree.coiter δ (range n).items (range n).complete

theorem unfold_tree (δ : Graph rank n) (i : Fin n) :
    tree δ i = Rational.Tree.node (δ i).1 (fun j => tree δ ((δ i).2 j)) :=
  Rational.Tree.unfold_coiter _ _ _ _

end JCA.RationalSearch
