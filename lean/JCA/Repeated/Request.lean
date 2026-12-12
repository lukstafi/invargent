import JCA.LinearExamples.Question
import JCA.Branching.Reduction

/- Round 35. Two calls to one term body. The second tuple of arguments
   is ground. The first tuple contains expressions in the unknown data. -/
namespace JCA.Repeated
open Pattern

variable {S : Type} {r : S → Nat} {h p : Nat}

structure Request (r : S → Nat) (h p : Nat) where
  left : Fin p → Pattern r (Fin h)
  right : Fin p → Tree r
  target : Pattern r (Option (Fin h))

def withResult {A : Type} (d : Fin h → A) (z : A) : Option (Fin h) → A
  | none => z
  | some i => d i

namespace Request
variable (Q : Request r h p)

def ask (d : Fin h → Tree r) (i : Fin p) := (Q.left i).eval d
def result (d : Fin h → Tree r) (z : Tree r) := Q.target.eval (withResult d z)

def Solution (d : Fin h → Tree r) (z : Tree r) (b : Pattern r (Fin p)) :=
  b.eval (Q.ask d) = Q.result d z ∧ b.eval Q.right = z

def Solvable := ∃ d z b, Q.Solution d z b

/-- A change of signature acts on both requests, including the unknown
    result slot, without any restriction on the labels of the answer. -/
def map {T : Type} {k : T → Nat} (F : Branching.Frames r k) : Request k h p where
  left i := F.term (Q.left i)
  right i := F.tree (Q.right i)
  target := F.term Q.target

theorem mapped {T : Type} {k : T → Nat} (F : Branching.Frames r k) {d z b}
    (ok : Q.Solution d z b) :
    (Q.map F).Solution (fun x => F.tree (d x)) (F.tree z) (F.term b) := by
  have eq : withResult (fun x => F.tree (d x)) (F.tree z) = fun x => F.tree (withResult d z x) :=
    funext fun x => by cases x <;> rfl
  constructor
  · have calls : (Q.map F).ask (fun x => F.tree (d x)) = fun x => F.tree (Q.ask d x) :=
      funext fun i => F.eval_term (Q.left i) d
    rw [calls,F.eval_term,result,map,eq,F.eval_term]
    exact congrArg F.tree ok.1
  · rw [map,F.eval_term]
    exact congrArg F.tree ok.2

theorem commute {T : Type} {k : T → Nat} (F : Branching.Frames r k) (ok : Q.Solvable) :
    (Q.map F).Solvable := by
  obtain ⟨_,_,_,h⟩ := ok
  exact ⟨_,_,_,Q.mapped F h⟩

/-- The two *values* required of the body are preserved by projection.
    No unification run needs to survive the projection here. -/
theorem pad_iff (P : Branching.Padding r) (A : Request Binary.Signature.arity h p) :
    ((A.map P.pad).Solvable) ↔ A.Solvable := by
  have back : (A.map P.pad).map P.unpad = A := by
    cases A
    simp only [map,P.roundtrip,P.roundtrip_tree]
  exact ⟨fun h => back ▸ (A.map P.pad).commute P.unpad h,A.commute P.pad⟩

end Request
end JCA.Repeated
