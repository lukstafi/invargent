import JCA.TwoRigid.Rules
import JCA.Chains.Occurrences

/- Count actual tree occurrences in all ground hypotheses. In particular,
   the projections may insert arbitrarily large trees in the right list.
   The measure agrees with the ground part of System.writtenSize. -/
namespace JCA.TwoRigid.Spec
open Chains
variable {A B C S : Type}

theorem nodes_inject (f : A → B) (t : Data A) : (inject f t).nodes = t.nodes := by
  induction t <;> simp_all [inject,Data.nodes]

theorem nodes_subterms (t : Data A) : (subterms t).length = t.nodes := by
  induction t <;> simp_all [subterms,Data.nodes]

def ruleNodes (es : List (Hyp A)) :=
  ((es.flatMap fun e => [e.1,e.2]).flatMap subterms).length

theorem ruleNodes_append (xs ys : List (Hyp A)) :
    ruleNodes (xs ++ ys) = ruleNodes xs + ruleNodes ys := by
  simp [ruleNodes]

theorem ruleNodes_cons (e : Hyp A) (xs : List (Hyp A)) :
    ruleNodes (e :: xs) = e.1.nodes + e.2.nodes + ruleNodes xs := by
  simp [ruleNodes,nodes_subterms,Nat.add_assoc]

private theorem uniformRules (es : List (Hyp A)) (k : Nat)
    (h : ∀ e ∈ es, e.1.nodes + e.2.nodes = k) :
    ruleNodes es = k * es.length := by
  induction es with
  | nil => simp [ruleNodes]
  | cons e es ih =>
    rw [ruleNodes_cons,h _ (.head _),ih (fun _ hm => h _ (.tail _ hm)),List.length_cons,
      Nat.mul_succ,Nat.add_comm]

variable (P : Spec C S)

def viewNodes (i : Bool) :=
  (P.machine.constants.items.map fun c => (P.view i c).nodes).sum

private def group (i : Bool) (cs : List C) : List (Symbol C S) :=
  cs.flatMap fun c => [.test i c,.emit i c,.plain false i c,.plain true i c]

private theorem group_size (i : Bool) (cs : List C) :
    ruleNodes ((group i cs).map (P.portRule true)) =
      7 * cs.length + (cs.map fun c => (P.view i c).nodes).sum := by
  induction cs with
  | nil => simp [ruleNodes,group]
  | cons c cs ih =>
    change ruleNodes (P.portRule true (.test i c) :: P.portRule true (.emit i c) ::
      P.portRule true (.plain false i c) :: P.portRule true (.plain true i c) ::
      (group i cs).map (P.portRule true)) = _
    rw [ruleNodes_cons,ruleNodes_cons,ruleNodes_cons,ruleNodes_cons,ih]
    simp only [portRule,atom,if_true,Data.nodes,dst,nodes_inject,List.length_cons,
      List.map_cons,List.sum_cons]
    omega

theorem portNodes_left :
    ruleNodes (P.ports.map (P.portRule false)) = 16 * P.machine.constants.items.length := by
  rw [uniformRules _ 2,List.length_map,P.length_ports]
  · omega
  · intro e h
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
    cases a <;> rfl

theorem portNodes_right :
    ruleNodes (P.ports.map (P.portRule true)) =
      14 * P.machine.constants.items.length + P.viewNodes false + P.viewNodes true := by
  have eq : P.ports = group false P.machine.constants.items ++
      group true P.machine.constants.items := by
    exact congrArg (group false P.machine.constants.items ++ ·)
      (List.append_nil (group true P.machine.constants.items))
  rw [eq,List.map_append,ruleNodes_append,P.group_size,P.group_size]
  unfold viewNodes
  omega

theorem ruleNodes_left :
    ruleNodes (P.rules false) = 16 * P.machine.constants.items.length + 16 := by
  let more : List (Hyp (Symbol C S)) := [false,true].flatMap fun b =>
    [false,true].map (okRule b)
  have eq : P.rules false = P.ports.map (P.portRule false) ++ more := rfl
  rw [eq,ruleNodes_append,P.portNodes_left]
  rfl

theorem ruleNodes_right :
    ruleNodes (P.rules true) =
      14 * P.machine.constants.items.length + P.viewNodes false + P.viewNodes true +
      8 * P.machine.states.items.length ^ 2 := by
  let more := [false,true].flatMap fun i => P.machine.states.items.flatMap fun s =>
    P.machine.states.items.map (P.checkRule i s)
  have eq : P.rules true = P.ports.map (P.portRule true) ++ more := rfl
  have len := P.length_rules_right
  rw [eq,List.length_append,List.length_map,P.length_ports] at len
  rw [eq,ruleNodes_append,P.portNodes_right,uniformRules more 4]
  · omega
  · intro e h
    obtain ⟨i,_,m⟩ := List.mem_flatMap.mp h
    obtain ⟨s,_,n⟩ := List.mem_flatMap.mp m
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp n
    rfl

end JCA.TwoRigid.Spec
