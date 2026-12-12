import JCA.PurePin.Verify

namespace JCA.PurePin
open Pattern Partition LinearExamples
open GroundPin renaming Alphabet → Kit
variable {S H : Type} {rank : S → Nat}

variable {X : Type} [DecidableEq X]

def put (v : X → Nat) (x : X) (k : Nat) (y : X) := if y = x then k else v y

def search (test : (X → Nat) → Bool) (limit : Nat) :
    List X → (X → Nat) → Option (X → Nat)
  | [], v => if test v then some v else none
  | x :: xs, v => (List.range (limit+1)).findSome? fun k => search test limit xs (put v x k)

variable {test : (X → Nat) → Bool} {limit : Nat} {keys : List X} {seed v : X → Nat}

theorem found (hit : search test limit keys seed = some v) : test v = true := by
  induction keys generalizing seed with
  | nil =>
    rw [search] at hit
    split at hit
    · cases hit; assumption
    · contradiction
  | cons x xs ih =>
    rw [search] at hit
    obtain ⟨_,_,_,_,ok,_⟩ := List.findSome?_eq_some_iff.mp hit
    exact ih ok

theorem find (ok : test v = true) (cap : ∀ x, v x ≤ limit)
    (rest : ∀ x, x ∉ keys → seed x = v x) :
    (search test limit keys seed).isSome = true := by
  induction keys generalizing seed with
  | nil =>
    have eq : seed = v := funext fun x => rest x (by simp)
    simp [search,eq,ok]
  | cons x xs ih =>
    rw [search,List.findSome?_isSome_iff]
    refine ⟨v x,List.mem_range.mpr (Nat.lt_succ_of_le (cap x)),ih ?_⟩
    intro y no
    by_cases e : y = x
    · simp [put,e]
    · rw [put,if_neg e]
      exact rest y (by simp [e,no])

open Monadic (classes sameClass)

theorem fix (es : Edges X) (v : X → Nat) (ok : Equal es v) (x : X) :
    v (classes es x) = v x := by
  induction es generalizing x with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨a,b⟩ := e
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp ok
    change v a = v b at head
    rw [classes]
    dsimp only
    split
    · rename_i h
      exact (ih tail b).trans (head.symm.trans (sameClass tail h.symm))
    · exact ih tail x

end JCA.PurePin
