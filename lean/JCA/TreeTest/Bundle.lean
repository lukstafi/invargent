import JCA.TreeTest.System
import JCA.Chains.Input

/- Glue local subterm tables together into the size certificates used
   by the binary encoding of simultaneous rigid equations. -/
namespace JCA.TreeTest.Goal
open Chains

variable {I C X A : Type}

structure Input (G : Goal C X) (n : Nat) where
  terms : List (Term C X)
  ground : List (Data C)
  lhs : G.lhs ∈ terms
  rhs : G.rhs ∈ terms
  left : ∀ e ∈ G.rules, e.1 ∈ ground
  right : ∀ e ∈ G.rules, e.2 ∈ ground
  closed : ClosedList terms
  closedGround : ClosedList ground
  termsBound : terms.length ≤ n
  groundBound : ground.length ≤ n
  rules : G.rules.length ≤ n

private theorem closed_flatMap (xs : List I) (f : I → List (Data A))
    (h : ∀ i, ClosedList (f i)) : ClosedList (xs.flatMap f) := by
  intro l r mem
  obtain ⟨i,hi,ht⟩ := List.mem_flatMap.mp mem
  exact (h i l r ht).imp (fun hl => List.mem_flatMap.mpr ⟨i,hi,hl⟩)
    (fun hr => List.mem_flatMap.mpr ⟨i,hi,hr⟩)

variable (goals : Binary.Cover I) (constants : Binary.Cover C)
    (variables : Binary.Cover X) (base : C) (G : I → Goal C X)

def size (n : Nat) :=
  goals.items.length * n + n + goals.items.length + constants.items.length + variables.items.length

/-- Each local table may have a different bound. A common upper bound
    yields a bound for the whole family, even with an empty cover. -/
def bundle {width : I → Nat} (B : ∀ i, Input (G i) (width i)) (n : Nat)
    (bound : ∀ i, width i ≤ n) :
    (system goals constants variables base G).Input (size goals constants variables n) where
  terms := goals.items.flatMap fun i => (B i).terms
  ground := goals.items.flatMap fun i => (B i).ground
  lhs i := List.mem_flatMap.mpr ⟨i,goals.complete i,(B i).lhs⟩
  rhs i := List.mem_flatMap.mpr ⟨i,goals.complete i,(B i).rhs⟩
  left i e h := List.mem_flatMap.mpr ⟨i,goals.complete i,(B i).left e h⟩
  right i e h := List.mem_flatMap.mpr ⟨i,goals.complete i,(B i).right e h⟩
  closed := closed_flatMap _ _ (fun i => (B i).closed)
  closedGround := closed_flatMap _ _ (fun i => (B i).closedGround)
  termsBound := by
    apply Nat.le_trans (Binary.Graph.length_flatMap _ _ n
      (fun i _ => Nat.le_trans (B i).termsBound (bound i)))
    unfold size; omega
  groundBound := by
    apply Nat.le_trans (Binary.Graph.length_flatMap _ _ n
      (fun i _ => Nat.le_trans (B i).groundBound (bound i)))
    unfold size; omega
  goals := by unfold system size; simp only; omega
  constants := by unfold system size; simp only; omega
  variables := by unfold system size; simp only; omega
  rules i := Nat.le_trans (Nat.le_trans (B i).rules (bound i)) (by unfold size; omega)

theorem reduction [DecidableEq I] [DecidableEq C] :
    HasAnswer (system goals constants variables base G).compile.D
      (system goals constants variables base G).compile.C ↔ ∃ d, ∀ i, (G i).Holds d :=
  (system goals constants variables base G).reduction

end JCA.TreeTest.Goal
