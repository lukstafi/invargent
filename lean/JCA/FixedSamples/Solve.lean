import JCA.FixedSamples.Assemble
import JCA.FixedSamples.Closure

namespace JCA.FixedSamples
open DAG Programs LinearExamples

variable {S A X B : Type} {rank : S → Nat} {m : Nat}
    [DecidableEq S] [DecidableEq A] [DecidableEq X]

attribute [local instance] tupleEq

def test (ss : Space S) (vs : Space (Column S m)) (r : List (Endpoints (Column S m))) :=
  check ss (edges vs Sum.inl r) (edges vs Sum.inr r)

variable (xs : Roster A) (ss : Roster S) (D C : Links A) (ok : A → Column S m → Bool)

theorem test_recorded (f : A → Column S m) :
    let vs := palette ss m
    let r := recorded xs vs (partition D) (partition (D ++ C)) f
    test (space ss) vs r ↔ Agrees D (low ∘ f) ∧
      ∀ g : Column S m → S, Fixes g → Agrees D (g ∘ f) → Agrees C (g ∘ f) := by
  intro vs r
  have left (g : Column S m → S) :
      Agrees (edges vs Sum.inl r) g ↔ Agrees D (g ∘ f) :=
    (agrees_together (partition D) f _ (fun v w =>
      (in_edges ..).trans (recorded_left xs vs _ _ f (refines D C) v w)) g).trans
      (partition_iff D _).symm
  have right (g : Column S m → S) :
      Agrees (edges vs Sum.inr r) g ↔ Agrees (D ++ C) (g ∘ f) :=
    (agrees_together (partition (D ++ C)) f _ (fun v w =>
      (in_edges ..).trans (recorded_right xs vs _ _ f v w)) g).trans
      (partition_iff _ _).symm
  simp only [test,check_iff,left,right,agrees_append]
  exact and_congr_right fun _ =>
    ⟨fun both g fixed hd => (both g fixed hd).2,
      fun cc g fixed hd => ⟨hd,cc g fixed hd⟩⟩

def decideColumns : Bool :=
  let vs := palette ss m
  let d := partition D
  let h := partition (D ++ C)
  (tables xs vs d h ok).any (test (space ss) vs)

theorem decide_iff [Nonempty S] :
    decideColumns xs ss D C ok ↔ ∃ f, Feasible D C ok f := by
  simp only [decideColumns,List.any_eq_true,tables_iff]
  constructor
  · rintro ⟨_,⟨f,good,rfl⟩,pass⟩
    exact ⟨f,good,(test_recorded xs ss D C f).mp pass⟩
  · rintro ⟨f,good,pass⟩
    exact ⟨_,⟨_,good,rfl⟩,(test_recorded xs ss D C f).mpr pass⟩

variable (coords : Roster X) (ds cs : Constraint rank X) (es : Samples rank X B)

/-- A single ordinary implication, any number of independent linear
    examples, and no restriction on the number of observable variables. -/
def solve : Bool :=
  decideColumns (points coords ss) ss (links ds) (links cs) (allowed es)

theorem solve_iff (only : ∀ s, rank s = 0) (base : Tree rank)
    (linear : Independent coords.items es) :
    solve ss coords ds cs es ↔ Plain ds cs es := by
  have : Nonempty S := ⟨label base⟩
  rw [solve,decide_iff,plain_iff only ds cs es base coords linear]

end JCA.FixedSamples
