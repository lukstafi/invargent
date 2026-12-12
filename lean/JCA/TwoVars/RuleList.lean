import JCA.TwoVars.Base
import JCA.TwoRigid.Rules

/- One extra equation per constant removes the output tag in the
   second reading only. All old ground equations remain available. -/
namespace JCA.TwoVars
open Chains TwoRigid
variable {C S : Type} (P : Spec C S)

def collapse (c : C) : Hyp (Symbol C S) :=
  (.leaf (.output true c),.leaf (.output false c))

def rules (side : Bool) : List (Hyp (Symbol C S)) :=
  if side then P.rules true ++ P.machine.constants.items.map collapse
  else P.rules false

theorem keeps (side : Bool) {u v : Raw C S} (h : Equates (P.rules side) u v) :
    Equates (rules P side) u v := by
  induction h with
  | refl => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih jh => exact .trans ih jh
  | fork _ _ ih jh => exact .fork ih jh
  | hyp e he =>
    cases side with
    | false => exact .hyp e he
    | true => exact .hyp e (List.mem_append_left _ he)

theorem equates_erase (side : Bool) (u : Raw C S) :
    Equates (rules P side) u (erase side u) := by
  induction u with
  | leaf a =>
    cases a with
    | output b c =>
      cases side with
      | false => exact .refl _
      | true =>
        cases b with
        | false => exact .refl _
        | true =>
          exact .hyp (collapse c) (List.mem_append_right _
            (List.mem_map.mpr ⟨c,P.machine.constants.complete _,rfl⟩))
    | _ => exact .refl _
  | fork _ _ ih jh => exact .fork ih jh

theorem normalize (side : Bool) (u : Raw C S) :
    Equates (rules P side) u (read P side u) :=
  .trans (keeps P side (P.normalize side u)) (equates_erase P side _)

theorem valid_rules (side : Bool) (e : Hyp (Symbol C S)) (h : e ∈ rules P side) :
    read P side e.1 = read P side e.2 := by
  cases side with
  | false => exact congrArg (erase false) (P.valid_rules false e h)
  | true =>
    rcases List.mem_append.mp h with old | new
    · exact congrArg (erase true) (P.valid_rules true e old)
    · obtain ⟨c,_,rfl⟩ := List.mem_map.mp new
      rfl

theorem length_rules_left :
    (rules P false).length = 8 * P.machine.constants.items.length + 4 :=
  P.length_rules_left

theorem length_rules_right :
    (rules P true).length = 9 * P.machine.constants.items.length +
      2 * P.machine.states.items.length ^ 2 := by
  rw [rules,if_pos rfl,List.length_append,List.length_map,P.length_rules_right]
  omega

end JCA.TwoVars
