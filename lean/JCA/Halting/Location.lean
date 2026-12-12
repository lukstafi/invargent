import JCA.Halting.Programs
import JCA.Programs.Blank

namespace JCA.Halting
open Turing
variable {Q A : Type} [DecidableEq Q] [DecidableEq A]
    (M : Machine Q A) (qs : Binary.Cover Q) (as : Binary.Cover A)

open Programs.Fixed

theorem producers (u v : List A) (i : Bool) :
    (matchOf M qs as u).K i = (matchOf M qs as v).K i :=
  Pin.K_fixed _ _ _ _ i

theorem consumers (u v : List A) (i : Bool) (j : Pin.Field (Option Bool) (Option Bool))
    (outside : i ≠ false ∨ j ≠ Pin.blank) :
    (matchOf M qs as u).U i j = (matchOf M qs as v).U i j :=
  Pin.U_fixed _ _ _ _ i j outside

theorem at_blank (w : List A) :
    (matchOf M qs as w).U false Pin.blank =
      (Pin.path (fixed M qs as)).write (ground M qs as w) :=
  Pin.at_blank ..

theorem distinct {u v : List A}
    (h : (matchOf M qs as u).U false Pin.blank = (matchOf M qs as v).U false Pin.blank) :
    u = v :=
  input_inj M qs as (Pin.blank_inj _ _ h)

end JCA.Halting
