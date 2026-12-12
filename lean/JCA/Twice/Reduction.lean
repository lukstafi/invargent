import JCA.Twice.Recover
import JCA.Twice.Complete

namespace JCA.Twice
open Words Normalize PairWords
variable {A S X : Type} {rank : S → Nat} {m : Nat}
    (s : Signature rank) (b : Letter rank) (f : A → Nat)

def instanceOf (ls : List (Gate A (Fin m))) := table ls.get

def source (es : System A (Fin m)) := instanceOf (Offsets.program m (emit 0 es))

def compile (es : System A (Fin m)) := (source es).pattern s b f

theorem paired (es : System A (Fin m)) : AtMostTwo (compile s b f es) :=
  twice s b f (source es)

theorem gates (ls : List (Gate A (Fin m))) : (instanceOf ls).Yes ↔ Gate.Feasible ls := by
  rw [instanceOf,table_iff]
  constructor
  · rintro ⟨σ,h⟩
    refine ⟨σ,fun g m => ?_⟩
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp m
    exact h j
  · rintro ⟨σ,h⟩
    exact ⟨σ,fun j => h _ (List.get_mem ..)⟩

theorem normalize_table (es : System A (Fin m)) : (source es).Yes ↔ Solvable es :=
  (gates _).trans ((LowerRun.feasible_iff (LowerRun.offset_ok es)).trans (normalize es))

variable (ne : s.g ≠ b) (inj : ∀ {x y}, f x = f y → x = y) (mono : Monadic.Mono rank)
include ne inj mono

/-- One plain implication and a single partial example. Every blank
    in the entire example is used in at most two positions. -/
theorem reduction (es : System A (Fin m)) :
    Example s b (compile s b f es) ↔ Solvable es := by
  rw [← normalize_table]
  exact ⟨Table.backward s b ne mono f _ inj,fun ⟨σ,h⟩ => Table.complete s b f _ σ h⟩

theorem arbitrary [DecidableEq X] (es : System A X) :
    Example s b (compile s b f (number es)) ↔ Solvable es :=
  (reduction s b f ne inj mono _).trans (number_iff es)

end JCA.Twice
