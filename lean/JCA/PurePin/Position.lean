import JCA.PurePin.Instance

namespace JCA.PurePin
open Pattern Partition LinearExamples
open GroundPin renaming Alphabet → Kit
variable {S H : Type} {rank : S → Nat}

namespace Blocks
open Port Partition.Instance
variable {R : Instance} {f : R.Item → R.Group} (ok : R.Balanced f)

def offset (i : R.Item) := (GroundPin.first ok i).pos.val

def shift : Port R → Nat
  | center i => start R (f i) + offset ok i
  | tip t => start R (f t.row) + offset ok t.row
  | _ => 0

theorem slide (t : R.Token) : (position ok t).val = offset ok t.row + t.pos.val := by
  have e := GroundPin.advance ok t
  change GroundPin.block R (f t.row) + (position ok t).val + 1 =
    GroundPin.block R (f t.row) + offset ok t.row + 1 + t.pos.val at e
  omega

theorem chain (p : Nat → Bool) (pre : Equal (D R) (p ∘ label (h R) (shift ok)))
    (j : R.Group) (k : Nat) (le : k ≤ R.capacity) :
    p 0 = p (start R j + k) := by
  obtain ⟨bridges,units⟩ := (premise R _).mp pre
  induction k using Nat.strongRecOn with
  | ind k ih =>
    cases k with
    | zero => exact bridges j
    | succ k =>
      obtain ⟨t,eq,pos⟩ := filled ok j ⟨k,le⟩
      have atK := slide ok t
      rw [pos] at atK
      change k = offset ok t.row + t.pos.val at atK
      have step := units t
      simp only [Function.comp_apply,label,h,shift,Nat.zero_add,eq] at step
      rw [show t.pos.val + 1 + (start R j + offset ok t.row) = start R j + (k+1)
        by omega] at step
      exact (ih (offset ok t.row) (by omega) (by omega)).trans step

theorem forward (A : Kit rank) (sol : R.Feasible) : question R A := by
  obtain ⟨f,hf⟩ := sol
  apply (criterion A (all R)).mpr
  refine ⟨shift hf,(premise R _).mpr ⟨fun _ => rfl,fun _ => rfl⟩,
    (conclusion R _).mpr (fun _ => rfl),?_⟩
  intro p stable
  apply (conclusion R _).mpr
  intro i
  exact chain hf p stable i.row i.pos.val (Nat.le_of_lt_succ i.pos.isLt)

end Blocks

end JCA.PurePin
