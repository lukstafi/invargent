import JCA.Stacks.Program

namespace JCA.Stacks

variable {Q A : Type} (c : Codec A) (M : List (Edge Q A))

theorem phases_length (b : Nat) : (phases b).items.length = 2*b + 4 := by
  simp [phases]
  omega

theorem states_length (qs : Binary.Cover Q) :
    (states c M qs).items.length = qs.items.length + M.length * (2*c.base + 4) := by
  simp only [states,List.length_append,List.length_map,List.length_flatMap,phases_length]
  change _ + ((List.finRange M.length).map
    (Function.const (Fin M.length) (2*c.base + 4))).sum = _
  rw [List.map_const,List.sum_replicate_nat,List.length_finRange]

def active (e : Edge Q A) : Bool :=
  match e.op with
  | .push _ | .pop _ => true
  | _ => false

private theorem sum_cost :
    (M.map fun e => (e.op.rules c).length + 2).sum =
      2*M.length + M.countP active * (2*c.base+5) := by
  induction M with
  | nil => simp
  | cons e M ih =>
    rw [List.map_cons,List.sum_cons,ih,List.countP_cons,List.length_cons,Nat.add_mul]
    unfold active at *
    cases e.op <;> simp [Op.rules,Block.core,Op.token] <;> omega

theorem edges_length :
    (compile c M).length = 2*M.length + M.countP active * (2*c.base+5) := by
  have enum : (List.finRange M.length).map M.get = M := by
    apply List.ext_getElem <;> simp
  rw [← sum_cost c M]
  conv => rhs; rw [← enum]
  simp only [compile,List.length_flatMap,block,List.length_cons,List.length_map,List.map_map]
  rfl

theorem edges_bound : (compile c M).length ≤ M.length * (2*c.base+7) := by
  have h := Nat.mul_le_mul_right (2*c.base+5) (List.countP_le_length (p := active) (l := M))
  rw [edges_length,show 2*c.base+7 = 2*c.base+5+2 by omega,Nat.mul_add M.length _ 2,Nat.mul_comm M.length 2]
  omega

end JCA.Stacks
