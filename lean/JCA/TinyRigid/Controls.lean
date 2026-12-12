import JCA.TinyRigid.Stream
import JCA.Turing.Controls
import JCA.Numbered.Bits

namespace JCA.TinyRigid
open Chains
variable {C X I : Type}

namespace Controls
open Turing

/-- Reading a one halts. A zero, including an implicit blank,
    repeats forever without moving. -/
def first : Machine Unit Bool := ⟨(),false,fun _ a => if a then none else some ((),a,.stay)⟩
def states : Binary.Cover Unit := ⟨[()],fun _ => .head _⟩
abbrev letters := Counter.pair

theorem repeat_zero (n : Nat) (w : List Bool) :
    first.haltsBy (false::w) n = false := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

def accepts := Query (reduced first states letters) (header first states letters)

theorem yes (w : List Bool) : accepts (stream first states letters (true::w)) :=
  (stream_iff ..).mpr ((Machine.halts_iff _ _).mpr ⟨0,rfl⟩)

theorem no (w : List Bool) : ¬ accepts (stream first states letters (false::w)) := by
  intro h
  obtain ⟨n,e⟩ := (Machine.halts_iff _ _).mp ((stream_iff ..).mp h)
  rw [repeat_zero] at e
  contradiction

theorem finite_test :
    Numbered.language Numbered.bounded (Numbered.finiteCode (Turing.Controls.bounce 1)) ∧
    ¬ Numbered.language Numbered.bounded (Numbered.finiteCode (Turing.Controls.bounce 2)) :=
  ⟨(Numbered.finite_reduction _).mpr Turing.Controls.one,
   fun h => Turing.Controls.two ((Numbered.finite_reduction _).mp h)⟩

theorem search_test :
    (∃ n, BinaryInput.accept (Numbered.code (Turing.Controls.bounce 1)) n = true) ∧
    ¬ ∃ n, BinaryInput.accept (Numbered.code (Turing.Controls.bounce 2)) n = true :=
  ⟨(Numbered.halts_iff _).mpr Turing.Controls.one,
    fun h => Turing.Controls.two ((Numbered.halts_iff _).mp h)⟩

end Controls

end JCA.TinyRigid
