import JCA.StackLog.Uniform
import JCA.Turing.Reduction

namespace JCA.Halting
open Turing
variable {Q A : Type} [DecidableEq Q] [DecidableEq A]
    (M : Machine Q A) (qs : Binary.Cover Q) (as : Binary.Cover A)

/-- Three ground-hypothesis rigid equations on two variables. -/
def instanceOf (w : List A) :=
  StackLog.rigid (compile M qs as) (states qs as) as goal (start M w)

theorem rigid_iff (w : List A) :
    (∃ d, (instanceOf M qs as w).Solves d) ↔ M.Halts w :=
  (StackLog.reduction ..).trans (Turing.reduction M qs as w)

/-- One system for all input words. The designated variable is
    the third variable in the system. -/
def fixed := StackLog.fixed (compile M qs as) (states qs as) as (.main M.initial) goal

def input := StackLog.word (compile M qs as)

theorem uniform (w : List A) :
    (∃ d, (fixed M qs as).Solves d ∧ d none = input M qs as w) ↔ M.Halts w :=
  (StackLog.fixed_iff ..).trans (Turing.reduction M qs as w)

omit [DecidableEq Q] [DecidableEq A] in
theorem input_inj {u v : List A} (h : input M qs as u = input M qs as v) : u = v :=
  StackLog.word_inj _ h

omit [DecidableEq Q] [DecidableEq A] in
theorem linear (w : List A) : Programs.Fixed.Pin.size (input M qs as w) = 2*w.length + 1 :=
  StackLog.word_size ..

end JCA.Halting
