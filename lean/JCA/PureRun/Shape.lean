import JCA.PureRun.Bridge

namespace JCA.PureRun
open Partition (Instance names names_size index_at slots_nd)
open PurePin.Blocks (Port output)
open GroundPin renaming Alphabet → Kit
open LinearExamples Pattern
variable {S : Type} {rank : S → Nat} (R : Instance)

theorem number_item (y : R.Output) :
    number R (item R y) = offset R + R.outputs.idxOf y := by
  obtain ⟨i,p⟩ := y
  refine Fin.cases ?_ (fun j => ?_) p <;> rfl

theorem onto (i : Fin (packet R).width) : ∃ x, encode R x = i := by
  have lt := Nat.lt_of_lt_of_eq i.isLt (width_eq R)
  rw [order,tail,List.length_cons] at lt
  simp only [List.length_append,List.length_map,names_size] at lt
  by_cases h0 : i.val = 0
  · exact ⟨.hub,Fin.ext ((encode_val R _).trans h0.symm)⟩
  by_cases h1 : i.val ≤ R.inputs.length
  · have pos : i.val-1 < R.inputs.length := by omega
    refine ⟨.target R.inputs[i.val-1],Fin.ext ?_⟩
    have idx : R.inputs.idxOf R.inputs[i.val-1] = i.val-1 := index_at (slots_nd _) _ pos
    rw [encode_val,number,idx]
    omega
  by_cases h2 : i.val ≤ R.inputs.length + R.groups
  · refine ⟨.left ⟨i.val-1-R.inputs.length,by omega⟩,Fin.ext ?_⟩
    rw [encode_val,number]
    simp only
    omega
  by_cases h3 : i.val ≤ R.inputs.length + R.groups + R.groups
  · refine ⟨.right ⟨i.val-1-R.inputs.length-R.groups,by omega⟩,Fin.ext ?_⟩
    rw [encode_val,number]
    simp only
    omega
  · have pos : i.val-offset R < R.outputs.length := by unfold offset; omega
    refine ⟨item R R.outputs[i.val-offset R],Fin.ext ?_⟩
    have idx : R.outputs.idxOf R.outputs[i.val-offset R] = i.val-offset R :=
      index_at (slots_nd _) _ pos
    rw [encode_val,number_item,idx]
    unfold offset
    omega

theorem encode_decode (i : Fin (packet R).width) : encode R (decode R i) = i := by
  obtain ⟨x,rfl⟩ := onto R i
  rw [decode_encode]

theorem lengths :
    (packet R).d.length = R.groups*(R.capacity+1) ∧
    (packet R).c.length = R.groups*(R.capacity+1) := by
  rw [d_eq,c_eq,List.length_map,List.length_map]
  exact (PurePin.Blocks.size R).2

namespace Packet
variable (p : Packet) (A : Kit rank)

theorem variables (rank : S → Nat) (e : Eqn rank (Fin p.width)) (he : e ∈ p.D rank ++ p.C rank) :
    ∃ x y, e = ⟨hole x,hole y⟩ := by
  rcases List.mem_append.mp he with h|h <;> obtain ⟨_,_,rfl⟩ := List.mem_map.mp h <;>
    exact ⟨_,_,rfl⟩

theorem ground (x : Fin p.width) : (p.exampleAt A x).vars = [] :=
  List.eq_nil_iff_forall_not_mem.mpr fun b _ => nomatch b

theorem independent : Independent (coords p.width).items [p.exampleAt A] := by
  intro e mem
  obtain rfl := List.mem_singleton.mp mem
  simp [Restricted.Linear,ground]
  induction (coords p.width).items <;> simp_all

structure Shape (A : Kit rank) : Prop where
  inRange : p.Valid
  onlyVars : ∀ e ∈ p.D rank ++ p.C rank, ∃ x y, e = ⟨hole x,hole y⟩
  split : ∃ f : Fin p.width → Bool, ∀ e ∈ p.pre, ∀ a ∈ p.post,
    f e.1 = false ∧ f e.2 = false ∧ f a.1 = true ∧ f a.2 = true
  sameLength : (p.D rank).length = (p.C rank).length
  complete : ∀ x, (p.exampleAt A x).vars = []
  linear : Independent (coords p.width).items [p.exampleAt A]

end Packet

theorem shape (A : Kit rank) : (packet R).Shape A := by
  refine ⟨valid R,Packet.variables _ _,⟨output ∘ decode R,?_⟩,?_,Packet.ground _ _,Packet.independent _ _⟩
  · rw [pre_eq,post_eq]
    intro e he a ha
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp he
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ha
    simp only [Function.comp_apply,rename,decode_encode]
    exact PurePin.Blocks.disjoint hx hy
  · simp only [Packet.D,Packet.C,PurePin.terms,Packet.pre,Packet.post,List.length_map,
      (lengths R).1,(lengths R).2]

end JCA.PureRun
