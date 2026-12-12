import JCA.TwoVars.Base
import JCA.StackLog.Write
import JCA.StackLog.Table

namespace JCA.TwoVars
open Chains TwoRigid
variable {C S : Type}

open Stacks StackLog
abbrev Hue := Fin 3
def next (i : Hue) : Hue := ⟨(i.val+1)%3,by omega⟩
variable {Q A : Type} (M : List (Edge Q A))

abbrev Ink := (Hue × Token M) ⊕ Hue
def paint (i : Hue) := inject (fun c : Token M => Sum.inl (α := Hue × Token M) (β := Hue) (i,c))

inductive Tape [DecidableEq A] : Hue → Data (Ink M) → Prop
  | stop (i) : Tape i (.leaf (.inr i))
  | cell (i) (t : Log M) {u} : parse M t = .step → Tape (next i) u →
      Tape i (.fork (paint M i t) u)

end JCA.TwoVars
