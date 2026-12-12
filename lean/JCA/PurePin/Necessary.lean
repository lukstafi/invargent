import JCA.PurePin.Edges

namespace JCA.PurePin
open Pattern Partition LinearExamples
open GroundPin renaming Alphabet → Kit
variable {S H : Type} {rank : S → Nat}

variable {X : Type} {A : Kit rank} {D C : Edges X} {h : X → Nat}

def diff (h l : X → Nat) (x : X) := (h x : Int) - (l x : Int)

def bit (p : Int → Bool) (k : Int) := decide (p k ≠ p 0)

theorem bit_iff (p : Int → Bool) (a b : Int) : bit p a = bit p b ↔ p a = p b := by
  unfold bit
  cases p 0 <;> cases p a <;> cases p b <;> decide

theorem required (yes : Problem A D C h) :
    ∃ l : X → Nat, Equal D l ∧ Equal C l ∧ Forces D C (diff h l) := by
  obtain ⟨H,P,ok,hi,ex⟩ := read _ _ _ _ yes
  obtain ⟨v,⟨lo,hv⟩,d⟩ := (ok ()).1
  have ed := (holds D v).mp d
  have ec := (holds C v).mp ((ok ()).2 v ⟨lo,hv⟩ d)
  refine ⟨A.length ∘ v,fun e m => congrArg A.length (ed _ m),
    fun e m => congrArg A.length (ec _ m),?_⟩
  intro p pre
  let q := bit p
  let w (x) := bump A q (v x) (h x)
  have member : inst P w := by
    refine ⟨recolor A q lo hi,fun x => ?_⟩
    rw [commute A q lo hi (by simp [q,bit]) _ (show (P x).eval hi = A.spine (h x)
      from (ex x).symm),← hv]
  have active : Holds (terms rank D) w := by
    apply (holds D w).mpr
    intro e m
    have same := (bit_iff p _ _).mpr (pre _ m)
    simp only [Function.comp_apply,diff] at same
    unfold w
    rw [ed e m] at same ⊢
    exact bump_same A q _ same
  intro e m
  have eq := congrArg A.length ((holds C w).mp ((ok ()).2 w member active) e m)
  simp only [w,bump_length,ec e m] at eq
  apply (bit_iff p _ _).mp
  simp only [Function.comp_apply,diff,ec e m]
  have b := Nat.add_left_cancel eq
  have inj {a b : Bool} (eq : a.toNat = b.toNat) : a = b := by
    cases a <;> cases b <;> first | rfl | contradiction
  exact inj b

end JCA.PurePin
