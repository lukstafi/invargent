import JCA.OffsetRun.GateSize
import JCA.OffsetRun.SAT

namespace JCA.OffsetRun
open Offsets Words.Normalize
open Words (Expr System Gate Signature letters)
variable {S A X : Type} {rank : S → Nat} {m : Nat}

theorem extra_program (gs : List (Gate A (Fin m ⊕ Nat))) :
    extras (program m gs) = extras gs := by
  simp only [program,extras,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro g _
  cases g <;> rfl

theorem extra_suffix (i : Nat) (e : Expr A X) :
    extras (suffix i e) = (e.filter Sum.isLeft).length + 6*(e.filter Sum.isRight).length := by
  induction e generalizing i with
  | nil => rfl
  | cons x xs ih =>
    have h := ih (i+1)
    cases x <;> simp [extras,suffix,extra,Sum.isLeft,Sum.isRight] at h ⊢ <;> omega

theorem extra_emit (i : Nat) (es : System A X) :
    extras (emit i es) = letters es + 6*Words.variables es := by
  induction es generalizing i with
  | nil => rfl
  | cons p es ih =>
    obtain ⟨e,f⟩ := p
    let j := i + (e.length+1)
    have a := extra_suffix i e
    have b := extra_suffix j f
    have t := ih (j + (f.length+1))
    simp only [extras,letters,Words.variables,emit,List.map_cons,List.sum_cons,List.map_append,join_sum,
      extra,List.flatMap_cons,List.filter_append,List.length_append,j] at a b t ⊢
    omega

theorem number_letters [DecidableEq X] (es : System A X) :
    letters (Words.number es) = letters es := by
  have h (xs : List X) (e : Expr A X) :
      ((Words.Number.expr xs e).filter Sum.isLeft).length = (e.filter Sum.isLeft).length := by
    induction e with
    | nil => rfl
    | cons x e ih =>
      cases x with
      | inl a => simp [Words.Number.expr,Sum.isLeft] at ih ⊢; exact ih
      | inr x =>
        cases eq : xs.finIdxOf? x <;>
          simp [Words.Number.expr,Sum.isLeft,eq] at ih ⊢ <;> exact ih
  simp only [letters,Words.number,List.length_flatMap,List.map_map,Function.comp_def,
    List.filter_append,List.length_append,h]

variable (s : Signature rank)

theorem exact_size (es : System A (Fin m)) (alphabet : List S) :
    (compile s es).size alphabet =
      alphabet.length + fixedSize (extent es) + (letters es + 6*Words.variables es) := by
  rw [← extent_eq s es,← extra_emit 0 es,← extra_program]
  exact build_exact s _ _

/-- Exact Direct.size beyond the alphabet. The argument is the
    number of clauses. No gates or patterns are constructed. -/
def forecast (k : Nat) := fixedSize (satGroups k) + 64*k

theorem forecast_exact (cs : Words.ThreeSAT.Formula Nat) (alphabet : List S) :
    (sat s cs).size alphabet = alphabet.length + forecast cs.length := by
  let es := Words.ThreeSAT.encode () cs
  obtain ⟨_,a,b⟩ := Words.ThreeSAT.input_counts () cs
  have l : letters (Words.number es) = 4*cs.length := (number_letters es).trans a
  have v : Words.variables (Words.number es) = 10*cs.length := by
    have eq := (Words.number_count es).2
    rw [length_total,length_total,l] at eq
    unfold es at eq ⊢
    omega
  unfold sat fromWords forecast
  rw [exact_size,sat_extent]
  change alphabet.length + fixedSize _ + (letters (Words.number es) + 6*Words.variables (Words.number es)) = _
  rw [l,v]
  omega

theorem forecast_run (cs : Words.ThreeSAT.Formula Nat) (alphabet : List S) :
    (satExecute s cs).1.size alphabet = alphabet.length + forecast cs.length :=
  BitRun.report_result (satRun s cs)
    (fun p => p.size alphabet = alphabet.length + forecast cs.length) (forecast_exact s cs alphabet)

end JCA.OffsetRun
