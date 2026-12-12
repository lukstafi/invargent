import JCA.Repeated.Universal
import JCA.Repeated.Size

/- The input is determined by the written conclusion, even when that
   conclusion has no solution. Read the head of the outermost cell. -/
namespace JCA.Repeated
open Branching Binary

namespace Rules
open Binary.Signature

variable {G S : Type} {L : Layout (G ⊕ Unit)} {k h : Nat} {r : S → Nat}
  (R : Rules L k) (P : Padding r)

def reader : Algebra (G ⊕ Unit) (Ground L) where
  fallback _ := R.base
  op
    | .inl g,xs => assemble R.base g xs
    | .inr _,xs => xs.headD R.base

def literalHead (s : Source L (Fin h)) := cell L () (encode L (fun _ => .a) s) (.a : Raw)

theorem read_head (s : Source L (Fin h)) :
    decode L R.reader (literalHead s) 0 = fill (fun _ => R.base) s := by
  rw [literalHead,decode_cell L _ R.binary]
  change decode L R.reader (encode L _ s) 0 = _
  rw [project_encode L _ (assemble R.base) (fun _ _ => rfl),fold_assemble]
  simp only [decode_atom]
  rfl

theorem read_term (s : Source L (Fin h)) :
    let t := Size.write P (resultAt (k+k+1)) (goalExpr s)
    back (P.unpad.tree (t.eval (fun _ => P.pad.tree (ground .a)))) = literalHead s := by
  have ok : One (literalHead s) :=
    (one_cell _ _ _).mpr ⟨one_encode (d := fun _ => (.a : Raw)) (fun _ => trivial) s,trivial⟩
  simp only [Size.write,Pattern.eval_sub,Pattern.eval]
  rw [P.pad.eval_term _ (fun _ => ground .a),P.roundtrip_tree,
    evaluate _ (fun _ => .a),goalExpr,cell_sub,encode_sub]
  exact back_ground ok

/-- Equal conclusions recover equal start terms at the base valuation. -/
theorem read_conclusion {x y t : Source L (Fin h)}
    (eq : (R.row P x t).conclusion = (R.row P y t).conclusion) :
    fill (fun _ => R.base) x = fill (fun _ => R.base) y := by
  have term : Size.write P (resultAt (k+k+1)) (goalExpr x) =
      Size.write P (resultAt (k+k+1)) (goalExpr y) :=
    congrArg Eqn.rhs (List.cons.inj eq).1
  rw [← R.read_head,← R.read_head,← read_term (k := k) P x,← read_term (k := k) P y,term]

end Rules

namespace History.Diagram

variable {A B U S : Type} [DecidableEq A] [DecidableEq B] [DecidableEq U] {r : S → Nat}
  (D : Diagram A B U) (a : Cover A) (b : Cover B) (u : Cover U) (P : Padding r)

/-- The only field containing the input is the right side of the
    unique conclusion equation. It determines the input tree exactly. -/
theorem question_inj {x y : T B}
    (eq : (D.question a b u P x).conclusion = (D.question a b u P y).conclusion) :
    x = y := by
  have same := (D.system a b u).read_conclusion P eq
  have view := congrArg (read Empty.elim) same
  simp only [read_fill,first,bundle,read_binary,read_literal,T.pair.injEq,true_and,and_true] at view
  simpa only [D.display_out] using congrArg (fun t : Point A B U => t.bind (D.display x)) view

end History.Diagram

namespace Indexed
open History

variable {A B U X S : Type} [DecidableEq A] [DecidableEq B] [DecidableEq U] {r : S → Nat}
  (D : Diagram A B U) (as : Cover A) (bs : Cover B) (us : Cover U)
  (P : Padding r) (input : X → T B)

theorem recovers {x y : X}
    (eq : (build D as bs us P input).family.conclusion x =
      (build D as bs us P input).family.conclusion y) :
    input x = input y :=
  D.question_inj as bs us P eq

end Indexed
end JCA.Repeated
