import JCA.Tiling.Promise

namespace JCA.Tiling
open Binary.Signature TwoObservations

/-- The common assignment can be prescribed before solving the tiling. -/
def Supplied {d : Nat} (U : Fin d → Prop) (D C : Bool → Constraint arity (Fin d))
    (z : Fin d → T) :=
  ∃ (X : Type) (E : Constraint arity (Fin d ⊕ X)),
    Valid U E ∧ Answers D C (projects E) ∧ projects E z ∧ ∀ row, Holds (D row) z

namespace Net

variable {S T' E C' A B : Type} {N : Net S T' E C' A B} {F : N.Facts}

namespace Ranks

variable (R : N.Ranks)

def inputLevel : N.Input → Nat
  | .raw c => R.level c
  | .reg k _ d => R.rank k + d.val
  | .check k _ _ _ => R.rank k
  | .transfer e _ _ _ => R.src (N.source e)

def outputLevel : N.Out → Nat
  | (.inl k,_) => R.rank k + N.depth k
  | (.inr e,_) => R.src (N.source e) + N.sourceDepth (N.source e)

theorem given (x : N.Input) : R.input x = shared (R.inputLevel x) := by cases x <;> rfl

theorem fixed_check {o : N.Output N.Input} (ok : N.Relevant F o) (k : Id N) (j : Bool) :
    observe R.input (o.check k j) = shared (R.rank k + N.depth k) := by
  have h := (ok (!k.side) R.input (R.compatible _)).check k j
  rw [if_neg (Bool.not_eq_self _).mp] at h
  exact h

/-- Even a different successful strategy produces these same values
    on the public input. The two rows are applied separately. -/
theorem fixed {o : N.Output N.Input} (ok : N.Relevant F o) (x : N.Out) :
    observe R.input (Index.body o x) = shared (R.outputLevel x) := by
  rcases x with ⟨k|e,b⟩
  · exact R.fixed_check ok k b
  · have h := (ok false R.input (R.compatible _)).transfer e b
    exact h.trans (R.fixed_check ok (.privateCopy e) false)

end Ranks

namespace Index

variable (J : N.Index F) (R : N.Ranks)

def height : J.V → Nat :=
  Fin.addCases (motive := fun _ => Nat)
    (fun i => R.inputLevel (J.inputs.items.get i))
    (fun i => R.outputLevel (J.outputs.items.get i))

def publicRow (i : J.V) := encode (shared (J.height R i))

theorem public_inputs : J.values (J.publicRow R) = R.input := by
  funext x
  rw [values,publicRow,decode_encode,height,input,Fin.addCases_left,get_ix,R.given]

theorem public_instance {o : N.Output N.Input} (ok : N.Relevant F o) :
    inst (J.roll o) (J.publicRow R) := by
  refine ⟨J.publicRow R,?_⟩
  intro i
  induction i using Fin.addCases with
  | left i => rw [roll,Fin.addCases_left,Pattern.eval]
  | right i =>
    apply (decode_inj _ _).mp
    rw [roll,Fin.addCases_right,written]
    change decode (J.publicRow R _) = observe (J.values (J.publicRow R)) _
    rw [J.public_inputs, R.fixed ok,publicRow,decode_encode,height,Fin.addCases_right]

theorem supplied_iff :
    Supplied J.U J.D J.C (J.publicRow R) ↔ Nonempty (N.Arrays F) := by
  constructor
  · rintro ⟨X,eq,valid,answer,_⟩
    exact (J.prefix_iff R).mp ⟨X,eq,valid,answer⟩
  · rintro ⟨W⟩
    have ok := (N.relevant_iff F _).mpr W.tests
    refine ⟨J.V,presentation J.U (J.roll W.output),
      presentation_valid _ _ (J.fresh W.output),?_⟩
    rw [(presentation_exact _ _).eq]
    refine ⟨J.make _ R ok,J.public_instance R ok,?_⟩
    intro row
    rw [holds_D,J.public_inputs]
    exact R.compatible row

end Index
end Net

namespace Torus

variable {n m : Nat} {B : Type} {D : Domino B m}

theorem src_le (s : Source n) : (ranks n D).src s ≤ n := by
  cases s with
  | rotation j => exact j.isLt
  | adjacent v => exact Nat.le_of_lt_succ (stage n v).isLt

theorem rank_le (k : Id (net n D)) : (ranks n D).rank k ≤ n := by
  cases k with
  | source s => exact src_le s
  | target t => exact Nat.le_of_lt_succ (((net n D).alphabet t).isLt)
  | privateCopy e => exact src_le _

theorem level_le (c : Ink (net n D)) : (ranks n D).level c ≤ n := by
  cases c with
  | source s => exact src_le s
  | target y => exact Nat.le_of_lt_succ y.isLt
  | privateCopy e => exact src_le _

theorem input_le (h : (net n D).Input) : (ranks n D).inputLevel h ≤ 3*n := by
  cases h with
  | raw c =>
    have := level_le (D := D) c
    rw [Net.Ranks.inputLevel];omega
  | reg k j i =>
    have := depth_le n D k
    have := rank_le (D := D) k
    rw [Net.Ranks.inputLevel];omega
  | check k =>
    have := rank_le (D := D) k
    rw [Net.Ranks.inputLevel];omega
  | transfer e =>
    have := src_le (D := D) ((net n D).source e)
    rw [Net.Ranks.inputLevel];omega

theorem output_le (x : (net n D).Out) : (ranks n D).outputLevel x ≤ 3*n := by
  rcases x with ⟨k|e,b⟩
  · have := depth_le n D k
    have := rank_le (D := D) k
    rw [Net.Ranks.outputLevel]; omega
  · have a : (net n D).sourceDepth ((net n D).source e) ≤ n+n :=
      depth_le n D (.privateCopy e)
    have := src_le (D := D) ((net n D).source e)
    rw [Net.Ranks.outputLevel];omega

variable (J : (net n D).Index (Fact n D))

theorem height_le (i : J.V) : J.height (ranks n D) i ≤ 3*n := by
  induction i using Fin.addCases with
  | left i => rw [Net.Index.height,Fin.addCases_left];exact input_le _
  | right i => rw [Net.Index.height,Fin.addCases_right];exact output_le _

theorem supplied :
    Supplied J.U J.D J.C (J.publicRow (ranks n D)) ↔ ∃ G, D.Tiled n G :=
  (J.supplied_iff (ranks n D)).trans (arrays_iff D n)

end Torus
end JCA.Tiling
