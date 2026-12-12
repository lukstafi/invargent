import JCA.Programs.Executable

/- Execute the declaration compiler and both placements of the blank.
   The scope is syntax generation. Select.lean proves the verdicts. -/
namespace JCA.Programs.Fixed.Smoke
open Chains.Controls

private def P := compile (conflict true)
#guard P.xs.items.length == 83
#guard (P.beta false).items.length == 9
#guard (P.gamma false).items.length == 6

private def w := Pin.word (conflict true) (.leaf true)
#guard Binary.nodes w == 839
#guard Binary.nodes (Pin.word (conflict true) (.fork (.leaf false) (.leaf true))) == 2515

private def M := Pin.matchOf (conflict true) () (.leaf true)
#guard (M.U false Pin.blank).vars.length == 3
#guard ((Pin.pair (conflict true) ()).post (Binary.Signature.ground w) false).rhs.vars.length == 8
#guard ((Pin.moved (conflict true) ()).post (Binary.Signature.ground w) false).rhs.vars.length == 276

end JCA.Programs.Fixed.Smoke
