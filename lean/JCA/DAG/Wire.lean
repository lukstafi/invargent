import JCA.DAG.Bits
import JCA.DAG.Tables

namespace JCA.DAG
namespace Codec
variable {α β : Type} {γ : α → Type}

/-- Decode a dependent pair, as in a constructor followed by exactly
    its declared number of child pointers. -/
def sigma (A : Codec α) (B : ∀ a, Codec (γ a)) : Codec (Σ a, γ a) where
  pack p := A.pack p.1 ++ (B p.1).pack p.2
  read s := do
    let (a,r) ← A.read s
    let (b,t) ← (B a).read r
    some (⟨a,b⟩,t)
  spec s p t := by
    obtain ⟨a,b⟩ := p
    constructor
    · intro h
      obtain ⟨⟨x,r⟩,e,k⟩ := Option.bind_eq_some.mp h
      obtain ⟨⟨y,u⟩,f,v⟩ := Option.bind_eq_some.mp k
      cases v
      simp only [(A.spec ..).mp e,((B a).spec ..).mp f,List.append_assoc]
    · rintro rfl
      rw [List.append_assoc]
      exact Option.bind_eq_some.mpr ⟨(a,_),(A.spec ..).mpr rfl,
        Option.bind_eq_some.mpr ⟨(b,t),((B a).spec ..).mpr rfl,rfl⟩⟩

def sum (A : Codec α) (B : Codec β) : Codec (α ⊕ β) where
  pack
    | .inl a => false :: A.pack a
    | .inr b => true :: B.pack b
  read
    | [] => none
    | false :: s => (A.read s).map fun p => (.inl p.1,p.2)
    | true :: s => (B.read s).map fun p => (.inr p.1,p.2)
  spec s v t := by
    cases s with
    | nil => cases v <;> simp
    | cons b s =>
      cases b <;> cases v <;>
        simp [Option.map_eq_some,Prod.exists,A.spec,B.spec]

def via (C : Codec α) (wrap : α → β) (unwrap : β → α)
    (f : ∀ a, unwrap (wrap a) = a) (g : ∀ b, wrap (unwrap b) = b) : Codec β where
  pack b := C.pack (unwrap b)
  read s := (C.read s).map fun p => (wrap p.1,p.2)
  spec s b t := by
    constructor
    · intro h
      obtain ⟨⟨a,u⟩,e,v⟩ := Option.map_eq_some.mp h
      cases v
      simpa only [f] using (C.spec ..).mp e
    · rintro rfl
      exact Option.map_eq_some.mpr ⟨(unwrap b,t),(C.spec ..).mpr rfl,by simp [g]⟩

end Codec
open Codec

variable {q n k K r : Nat} (rank : Fin q → Nat)

def cell (n k : Nat) : Codec (Cell rank n k) :=
  let args := fun f => (index k).vec (rank f)
  let nodes := sigma (γ := fun f => Vector (Fin k) (rank f)) (index q) args
  (sum (index n) nodes).via
    (fun | .inl i => .input i | .inr ⟨f,a⟩ => .node f a)
    (fun | .input i => .inl i | .node f a => .inr ⟨f,a⟩)
    (by rintro (_|⟨_,_⟩) <;> rfl) (by intro c; cases c <;> rfl)

def plan (n k : Nat) : Codec (Plan rank n k) :=
  (sigma (γ := fun _ => Vector (Fin k) n) ((cell rank n k).vec k)
    (fun _ => (index k).vec n)).via
    (fun p => ⟨p.1,p.2⟩) (fun p => ⟨p.nodes,p.roots⟩)
    (fun _ => rfl) (fun _ => rfl)

abbrev Candidate {q : Nat} (rank : Fin q → Nat) (n K : Nat) :=
  Σ k : Fin (K+1), Plan rank n k.val

def candidate (n K : Nat) : Codec (Candidate rank n K) :=
  sigma (index (K+1)) (fun k => plan rank n k.val)


def cellBits (q n K r : Nat) := n + q + r*K + 1

theorem cell_size (arity : ∀ g, rank g ≤ r) (bound : k ≤ K) (c : Cell rank n k) :
    ((cell rank n k).pack c).length ≤ cellBits q n K r := by
  unfold cellBits
  cases c with
  | input i =>
    change (false :: (index n).pack i).length ≤ _
    rw [List.length_cons]
    have le := index_size i
    omega
  | node f a =>
    change (true :: ((index q).pack f ++ ((index k).vec (rank f)).pack a)).length ≤ _
    rw [List.length_cons,List.length_append]
    have lab := index_size f
    have args := Nat.le_trans ((index k).vec_size index_size a)
      (Nat.mul_le_mul (arity f) bound)
    omega

theorem plan_size (arity : ∀ g, rank g ≤ r) (bound : k ≤ K) (B : Plan rank n k) :
    ((plan rank n k).pack B).length ≤ K * cellBits q n K r + n*K := by
  change (((cell rank n k).vec k).pack B.nodes ++ ((index k).vec n).pack B.roots).length ≤ _
  rw [List.length_append]
  exact Nat.add_le_add
    (Nat.le_trans ((cell rank n k).vec_size (cell_size rank arity bound) B.nodes)
      (Nat.mul_le_mul_right _ bound))
    (Nat.le_trans ((index k).vec_size index_size B.roots) (Nat.mul_le_mul_left _ bound))

/-- Unary indices suffice for a polynomial bound on actual bits, including
    the node count, tags, labels, child pointers and all variable roots. -/
def maxBits (q n K r : Nat) := K + 1 + (K * cellBits q n K r + n*K)

theorem candidate_size (arity : ∀ g, rank g ≤ r) (B : Candidate rank n K) :
    ((candidate rank n K).pack B).length ≤ maxBits q n K r := by
  change ((index (K+1)).pack B.1 ++ (plan rank n B.1.val).pack B.2).length ≤ _
  rw [List.length_append]
  exact Nat.add_le_add (index_size B.1) (plan_size rank arity (Nat.le_of_lt_succ B.1.isLt) _)

end JCA.DAG
