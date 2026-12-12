import JCA.OffsetRun.Document
import JCA.OffsetRun.CoupledPrefix

namespace JCA.OffsetRun.Coupled
open Words Monadic

variable {S T I A : Type} {rank : S → Nat} {target : T → Nat} {n : Nat}
    (s : Signature target) (targetMono : Mono target)

def flatWords (es : System A (Fin n)) := Flat.serialize targetMono (execute s es)
def flatSAT (cs : ThreeSAT.Formula Nat) := Flat.serialize targetMono (satExecute s cs)

theorem flat_compiled [Subsingleton A] (a : A) (es : System A (Fin n)) (alphabet : List T) :
    let l := Direct.cells es
    let out := flatWords s targetMono es
    out.2 ≤ (budget 1*6^4 + 8*(space 1*6^4) + 7)*(l+1)^4 ∧
    out.1.size alphabet ≤ alphabet.length + space 1*6^4*(l+1)^4 ∧
    (out.1.decode.Yes ↔ Solvable es) :=
  Flat.transport targetMono _ alphabet (compiled s a targetMono es alphabet)

theorem flat_three_sat (cs : ThreeSAT.Formula Nat) (alphabet : List T) :
    let out := flatSAT s targetMono cs
    out.2 ≤ (satWork + 8*satSpace + 7)*(cs.length+1)^4 ∧
    out.1.size alphabet ≤ alphabet.length + satSpace*(cs.length+1)^4 ∧
    (out.1.decode.Yes ↔ ThreeSAT.Sat cs) :=
  Flat.transport targetMono _ alphabet (three_sat s targetMono cs alphabet)

theorem flat_forecast (cs : ThreeSAT.Formula Nat) (alphabet : List T) :
    (flatSAT s targetMono cs).1.size alphabet = alphabet.length + forecast cs.length :=
  (Flat.exact targetMono (satExecute s cs) alphabet).2.1.trans (forecast_run s cs alphabet)

variable [DecidableEq S] [DecidableEq I] [Subsingleton (Letter rank)]
    (U : Fin n → Prop) [DecidablePred U] (mono : Mono rank)
    (alphabet : List S) (is : List I) (D C : I → Constraint rank (Fin n))

def flatPrefix := Flat.serialize targetMono (prefixExecute s U mono alphabet is D C)

variable (base : Alphabet rank) (all : ∀ a, a ∈ alphabet) (cover : ∀ i, i ∈ is)
include base all cover

theorem flat_prefix (symbols : List T) :
    let l := Direct.size alphabet is D C
    let out := flatPrefix s targetMono U mono alphabet is D C
    out.2 ≤ (prefixWork + 8*prefixSpace + 7)*(l+1)^20 ∧
    out.1.size symbols ≤ symbols.length + prefixSpace*(l+1)^20 ∧
    (out.1.decode.Yes ↔ HasPrefixAnswer U D C) :=
  Flat.transport targetMono _ symbols
    (prefix_reduction s U mono alphabet is D C base all cover targetMono symbols)

theorem flat_plain (symbols : List T) :
    let l := Direct.size alphabet is D C
    let out := flatPrefix s targetMono (fun _ => False) mono alphabet is D C
    out.2 ≤ (prefixWork + 8*prefixSpace + 7)*(l+1)^20 ∧
    out.1.size symbols ≤ symbols.length + prefixSpace*(l+1)^20 ∧
    (out.1.decode.Yes ↔ HasAnswer D C) :=
  Flat.transport targetMono _ symbols
    (plain_reduction s mono alphabet is D C base all cover targetMono symbols)

end JCA.OffsetRun.Coupled
