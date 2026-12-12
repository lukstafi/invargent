import JCA.TwoVars.Base
import JCA.TwoRigid.Images

namespace JCA.TwoVars
open Chains TwoRigid
variable {C S : Type} (P : Spec C S)

/-- Merging output colours never creates or removes a test pair. -/
theorem erase_right (l r : Raw C S) :
    erase true (P.right l r) = P.right (erase true l) (erase true r) := by
  cases l with
  | fork => rfl
  | leaf a =>
    cases a with
    | check i s =>
      cases r with
      | fork => rfl
      | leaf b =>
        cases b with
        | check j t =>
          by_cases e : i = j <;> simp [erase,inject,merge,Spec.right,e]
        | _ => rfl
    | _ => rfl

theorem read_fork (side : Bool) (l r : Raw C S) :
    read P side (.fork l r) = P.join side (read P side l) (read P side r) := by
  cases side with
  | false => rw [read_left,read_left,read_left,Spec.read]
  | true => exact erase_right P (P.read true l) (P.read true r)

theorem erase_output (b : Bool) (t : Data C) :
    erase true (dst b t : Raw C S) = dst false t := by
  induction t with
  | leaf => rfl
  | fork l r ih jh =>
    change Data.fork (erase true (dst b l)) (erase true (dst b r)) = _
    rw [ih,jh]
    rfl

theorem read_dst (side : Bool) (t : Data C) : read P side (dst false t) = dst false t := by
  cases side with
  | false => rw [read_left,Spec.read_dst]
  | true => rw [read,Spec.read_dst,erase_output]

end JCA.TwoVars
