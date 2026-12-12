import JCA.Unary.GuardCounts
import JCA.Unary.Compile
import JCA.Words.Counts

namespace JCA.Unary.Guarded
variable {A X B : Type} [Subsingleton A] [DecidableEq X] [DecidableEq B]

local instance letters : DecidableEq A := fun a b => .isTrue (Subsingleton.elim a b)

variable {U : Type} (a : U)
variable (cs : Words.CNF B) (gs : GuardList A X B) (es : System A X)

def compile : Words.ThreeSAT.Formula Nat := CNF.numbered (build cs gs es)

local instance hashed : Hashable (Node A X B) where
  hash
    | .arith w => CNF.hashWire w
    | .flag _ => 7
    | .suffix c => mixHash 8 (hash c.length)

def compileFast : Words.ThreeSAT.Formula Nat := CNF.fastNumbered (build cs gs es)

@[csimp] theorem compile_eq : @compile = @compileFast := by
  funext A X B _ _ _ cs gs es
  exact (CNF.fast_eq (build cs gs es)).symm

theorem compile_iff : Words.ThreeSAT.Sat (compile cs gs es) ↔
    ∃ σ v, Words.Guarded σ v cs gs es :=
  (CNF.numbered_iff _).trans (build_iff cs gs es)

theorem compile_size : (compile cs gs es).length = cost cs gs es := by
  rw [compile,CNF.numbered,List.length_map,build_size]

theorem compile_bound : CNF.Within (3 * cost cs gs es) (compile cs gs es) := by
  rw [← build_size]
  exact CNF.numbered_bound _

/-- Recover both the word and Boolean assignments from a numeric model. -/
def extract (v : Nat → Bool) : (X → List A) × (B → Bool) :=
  let u := CNF.restore (build cs gs es) v
  (solution gs es u,flags u)

theorem extract_solves {v : Nat → Bool} (h : CNF.Models v (compile cs gs es)) :
    Words.Guarded (extract cs gs es v).1 (extract cs gs es v).2 cs gs es :=
  build_sound (CNF.restore_model h)

/-- Express the whole guarded instance as one ordinary word system.
    Only a occurs as a letter in the output. -/
def reduce : System U (Words.ThreeSAT.Var Nat) :=
  Words.ThreeSAT.encode a (compile cs gs es)

theorem reduce_iff : Words.Solvable (reduce a cs gs es) ↔
    ∃ σ v, Words.Guarded σ v cs gs es :=
  (Words.ThreeSAT.word_reduction a _).trans (compile_iff cs gs es)

theorem reduce_size :
    (reduce a cs gs es).length = 4 * cost cs gs es ∧
      Words.Normalize.symbols (reduce a cs gs es) = 14 * cost cs gs es := by
  rw [reduce,Words.Normalize.length_total]
  obtain ⟨m,l,v⟩ := Words.ThreeSAT.input_counts a (compile cs gs es)
  rw [m,l,v,compile_size]
  omega

end JCA.Unary.Guarded
