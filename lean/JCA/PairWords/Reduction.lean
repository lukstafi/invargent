import JCA.PairWords.Products
import JCA.PairWords.Forward
import JCA.Offsets.Reduction

namespace JCA.PairWords
open Words Normalize
variable {S A X : Type} {rank : S → Nat} {m : Nat}
    (s : Signature rank) (b : Letter rank) (f : A → Nat)

structure Problem (rank : S → Nat) where
  n : Nat
  d : Bool → Clause rank n
  c : Bool → Clause rank n

def Problem.Yes (p : Problem rank) := HasAnswer p.d p.c

def problem (ls : List (Gate A (Fin m))) : Problem rank :=
  ⟨extent m ls.length,pre (sample s b f ls.get),post s b _⟩

def compile (es : System A (Fin m)) :=
  problem s b f (Offsets.program m (emit 0 es))

variable (ne : s.g ≠ b) (inj : ∀ {x y}, f x = f y → x = y) (mono : Monadic.Mono rank)
include ne inj mono

theorem gates (ls : List (Gate A (Fin m))) :
    (problem s b f ls).Yes ↔ Gate.Feasible ls := by
  constructor
  · intro a
    obtain ⟨v,w,ok,read⟩ := decode s b ne mono (sample := sample s b f ls.get)
      (fun _ => high s b ls.get ne f) a
    refine ⟨fun i => Code.decode s b f (w (base ls.length i)),?_⟩
    have all := solutions (Check.protocol s b ((sample_iff ..).mp ok)) read ne inj
    intro g h
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp h
    exact all i
  · rintro ⟨σ,g⟩
    exact forward s b f ls.get σ fun i => g _ (List.get_mem ..)

/-- Two plain rows with only one nonempty conclusion can express
    arbitrary word equations using two unary symbols and a constant.
    No restriction is placed on words supplied by a candidate answer. -/
theorem reduction (es : System A (Fin m)) :
    (compile s b f es).Yes ↔ Solvable es :=
  (gates s b f ne inj mono _).trans ((LowerRun.feasible_iff (LowerRun.offset_ok es)).trans
    (normalize es))

theorem arbitrary [DecidableEq X] (es : System A X) :
    (compile s b f (number es)).Yes ↔ Solvable es :=
  (reduction s b f ne inj mono _).trans (number_iff es)

end JCA.PairWords
