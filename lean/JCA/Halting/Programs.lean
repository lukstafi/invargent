import JCA.Halting.Rigid
import JCA.Programs.Executable

namespace JCA.Halting
open Turing
variable {Q A : Type} [DecidableEq Q] [DecidableEq A]
    (M : Machine Q A) (qs : Binary.Cover Q) (as : Binary.Cover A)

open Programs Programs.Fixed

def pair := Pin.pair (fixed M qs as) none
def moved := Pin.moved (fixed M qs as) none
def matchOf (w : List A) := Pin.matchOf (fixed M qs as) none (input M qs as w)
def code (w : List A) := Pin.word (fixed M qs as) (input M qs as w)
def ground (w : List A) := Binary.Signature.ground (code M qs as w)

theorem ground_inj {u v : List A} (h : ground M qs as u = ground M qs as v) : u = v :=
  input_inj M qs as (Pin.input_inj _ h)

theorem code_size (w : List A) :
    Binary.nodes (code M qs as w) ≤ (2*w.length + 1) * Pin.coefficient (fixed M qs as).augment.alphabet :=
  StackLog.binary_size ..

theorem conclusion (w : List A) : (pair M qs as).accepts (ground M qs as w) ↔ M.Halts w :=
  (Pin.fixed ..).trans (uniform M qs as w)

theorem premise (w : List A) : (moved M qs as).tests (ground M qs as w) ↔ M.Halts w :=
  (Pin.premise ..).trans (uniform M qs as w)

theorem typable (w : List A) : (matchOf M qs as w).Typable ↔ M.Halts w :=
  (Pin.interfaces (fixed M qs as) none (input M qs as w)
    (fun _ => fun _ => False) (fun _ => True)).2.2.1.trans (uniform M qs as w)

/-- Every machine has a fixed two-clause match with one ground
    position in one consumer declaration depending on the word. -/
theorem inhabits (w : List A) (Γ : InvarGenT.Env) (inv : InvarGenT.Invariant) :
    Core.Inhabits (matchOf M qs as w) Core.binary Γ inv ↔ M.Halts w :=
  (Pin.match_iff ..).trans (uniform M qs as w)

end JCA.Halting
