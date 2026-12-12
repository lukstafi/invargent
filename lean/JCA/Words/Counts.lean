import JCA.Words.ThreeSAT

namespace JCA.Words

variable {A X : Type} {S : Type} {rank : S → Nat}

def letters (es : System A X) := (es.flatMap fun e => (e.1 ++ e.2).filter Sum.isLeft).length
def variables (es : System A X) := (es.flatMap fun e => (e.1 ++ e.2).filter Sum.isRight).length

namespace Normalize

theorem length_total (es : System A X) : symbols es = letters es + variables es := by
  have count (e : Expr A X) : e.length =
      (e.filter Sum.isLeft).length + (e.filter Sum.isRight).length := by
    induction e with
    | nil => rfl
    | cons a e ih => cases a <;> simp [Sum.isLeft,Sum.isRight] <;> omega
  induction es with
  | nil => rfl
  | cons eq es ih =>
    obtain ⟨e,f⟩ := eq
    simp only [symbols,letters,variables,List.map_cons,List.sum_cons,List.flatMap_cons,
      List.length_append] at ih ⊢
    have := count (e ++ f)
    rw [List.length_append] at this
    omega

theorem suffix_count (i : Nat) (e : Expr A X) :
    (Gate.support (suffix i e)).length =
      2 * (e.filter Sum.isLeft).length + 3 * (e.filter Sum.isRight).length + 1 := by
  induction e generalizing i with
  | nil => rfl
  | cons a e ih =>
    specialize ih (i+1)
    unfold Gate.support at ih ⊢
    cases a <;> simp [suffix,Gate.names,Sum.isLeft,Sum.isRight] at ih ⊢ <;> omega

theorem support_count (i : Nat) (es : System A X) :
    (Gate.support (emit i es)).length =
      2 * letters es + 3 * variables es + 4 * es.length := by
  induction es generalizing i with
  | nil => rfl
  | cons eq es ih =>
    obtain ⟨e,f⟩ := eq
    have l := suffix_count i e
    have r := suffix_count (i+(e.length+1)) f
    specialize ih (i+(e.length+1)+(f.length+1))
    simp only [Gate.support,letters,variables,emit,List.flatMap_cons,List.flatMap_append,
      List.length_append,List.length_cons,List.filter_append,Gate.names,List.length_nil] at ih l r ⊢
    omega

end Normalize

theorem compile_count (es : System (Letter rank) X) :
    (wires (compile es).xs).length = 2 + 8 * letters es + 12 * variables es + 16 * es.length ∧
    (compile es).code.length = 2 + 11 * letters es + 16 * variables es + 23 * es.length := by
  rw [wire_count,Batch.code,row_count]
  simp only [compile,Gate.batch,List.length_attach,List.length_map,
    Normalize.support_count,Normalize.gate_count,Normalize.length_total]
  omega

namespace ThreeSAT

theorem input_counts (g : A) (cs : Formula X) :
    (encode g cs).length = 4 * cs.length ∧ letters (encode g cs) = 4 * cs.length ∧
    variables (encode g cs) = 10 * cs.length := by
  induction cs with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons c cs ih =>
    simp only [encode,List.flatMap_cons,letters,variables,List.flatMap_append,
      List.length_append,List.length_cons] at ih ⊢
    have len : (block g c).length = 4 := rfl
    have l : letters (block g c) = 4 := rfl
    have v : variables (block g c) = 10 := rfl
    unfold letters at l
    unfold variables at v
    omega

theorem output_counts (g : Letter rank) (cs : Formula X) :
    let b := compile (encode g cs)
    (wires b.xs).length = 2 + 216 * cs.length ∧ b.code.length = 2 + 296 * cs.length := by
  have counts := input_counts g cs
  have sizes := compile_count (encode g cs)
  dsimp
  omega

end ThreeSAT
end JCA.Words
