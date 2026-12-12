import JCA.Unary.Circuit
import JCA.Unary.Certificate

namespace JCA.Unary.CNF
open JCA.Words.ThreeSAT Binary
variable {A X : Type}

def recover (W : Nat) (v : Wire A X → Bool) (x : X) :=
  number W (fun i => v (.input x i))

theorem adder_sound {W : Nat} {v : Wire A X → Bool} {z t}
    (h : Models v (adder W z t)) :
    number W (fun i => v (sumBit (z :: t) i)) =
      number W (fun i => v (atomBit z i)) + number W (fun i => v (sumBit t i)) := by
  simp only [adder,combined,pinned,indexed] at h
  obtain ⟨⟨start,steps⟩,stop⟩ := h
  have ripple : Ripple W (fun i => v (atomBit z i)) (fun i => v (sumBit t i))
      (fun i => v (.carry z t i)) (fun i => v (sumBit (z :: t) i)) :=
    fun i hi => outputs (steps i hi)
  have total := ripple_correct ripple
  simpa only [start,stop,bit,Bool.false_eq_true,if_false,Nat.mul_zero,Nat.add_zero] using total.symm

theorem emit_sound {W : Nat} {v : Wire A X → Bool} (literals : ∀ b, v (.fixed b) = b)
    (pos : 0 < W) {w} (h : Models v (emitWord W w)) :
    number W (fun i => v (sumBit w i)) = length (recover W v) w := by
  induction w with
  | nil => simp only [sumBit,literals,number_false,length]
  | cons z t ih =>
    rw [emitWord,combined] at h
    rw [adder_sound h.1,ih h.2]
    cases z with
    | inl =>
      have fits : 1 < 2 ^ W := Nat.lt_of_le_of_lt pos (Nat.lt_two_pow_self)
      simp only [length,atomBit,literals,number_digits fits]
    | inr => rfl

theorem readout {s : System A X} {v : Wire A X → Bool} (h : Models v (generate s)) :
    Balanced s (recover (width (symbols s).length) v) := by
  obtain ⟨literals,checks⟩ := (generated v s).mp h
  intro p hp
  have check := checks p hp
  simp only [test,combined,indexed,equals] at check
  have pos : 0 < width (symbols s).length := Nat.zero_lt_succ _
  rw [← emit_sound literals pos check.1.1,← emit_sound literals pos check.1.2]
  exact (read_iff _ _ _).mpr check.2

theorem generate_sound [Subsingleton A] {s : System A X} {v : Wire A X → Bool}
    (h : Models v (generate s)) :
    Solves s (instantiate s (recover (width (symbols s).length) v)) :=
  instantiate_solves (readout h)

end JCA.Unary.CNF
