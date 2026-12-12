import JCA.Designated.Joint
import JCA.Designated.One

namespace JCA.Designated
open Pattern Certificate

variable {S : Type} {rank : S → Nat} {n : Nat}
    (U K : Mask n) (order : Comparison n) (T : Mask n) (mode : Rule)
    (D C : System rank n) (pub : Comparison n) (priv : Mask n)

variable [DecidablePred U] [DecidablePred T] [DecidableRel pub]

instance closedDec : Decidable (PublicClosed U T pub) := by
  unfold PublicClosed
  infer_instance

instance inputsDec : Decidable (InputOnly (retained U T) D) :=
  decidable_of_iff (∀ e ∈ D, ∀ x, x ∈ e.lhs.vars ∨ x ∈ e.rhs.vars → retained U T x)
    (by simp [InputOnly])

omit [DecidablePred U] [DecidableRel pub] in
theorem inputs_shallow (A : Alphabet rank) (W : Written D C)
    (inputs : InputOnly (retained U T) D) :
    HasLead U K order T mode (fun _ : Unit => D) (fun _ => C) pub priv ↔
      ∃ E, Bounded (limit n W.nodes.length) E ∧ Single U K order T mode D C pub priv E := by
  constructor
  · intro h
    obtain ⟨_,_,yes⟩ := (inputs_joint priv inputs).mp h
    obtain ⟨_,le,ok⟩ := joint_core yes
    obtain ⟨_,_,size,_,result⟩ := joint_small W A le ok
    exact ⟨_,size,joint_single priv result⟩
  · exact fun ⟨_,_,h⟩ => ⟨_,_,h⟩

variable [DecidableEq S] [DecidablePred K] [DecidableRel order] [DecidablePred priv]
    (base : Tree rank) (letters : List S)

/-- With arbitrary read permissions, including a single forbidden
    carrier edge, input-only premises still admit complete synthesis. -/
theorem leadOne_inputs (A : Alphabet rank) (all : ∀ s, s ∈ letters)
    (inputs : InputOnly (retained U T) D) :
    (leadOne U K order T mode D C pub priv base letters).isSome ↔
      HasLead U K order T mode (fun _ : Unit => D) (fun _ => C) pub priv := by
  constructor
  · intro h
    obtain ⟨_,e⟩ := Option.isSome_iff_exists.mp h
    exact ⟨_,_,leadOne_sound _ _ _ _ _ _ _ _ _ _ _ A e⟩
  · intro ok
    obtain ⟨E,b,h⟩ := (inputs_shallow U K order T mode D C pub priv A
      (Decision.written D C) inputs).mp ok
    rw [leadOne]
    split
    · rfl
    · exact search_complete _ _ all b ((single_correct _ _ _ _ _ _ _ _ _ _ A E).mpr h)

/-- Run the same solver on either decidable class. -/
def decideSupported (A : Alphabet rank) (all : ∀ s, s ∈ letters)
    (supported : PublicClosed U T pub ∨ InputOnly (retained U T) D) :
    Decidable (HasLead U K order T mode (fun _ : Unit => D) (fun _ => C) pub priv) :=
  decidable_of_iff ((leadOne U K order T mode D C pub priv A.base letters).isSome = true)
    (supported.elim (leadOne_iff _ _ _ _ _ _ _ _ _ _ _ A all)
      (leadOne_inputs _ _ _ _ _ _ _ _ _ _ _ A all))

end JCA.Designated
