import JCA.Monadic.Reduction
import JCA.Decision.Finite

namespace JCA.Monadic
open Words

variable {A X I : Type} {is : List I}

variable {S : Type} {rank : S → Nat} {n : Nat} [DecidableEq S]
    {U : Fin n → Prop} [DecidablePred U] {mono : Mono rank}
    {D C : I → Constraint rank (Fin n)} {tips : Tips rank n}

theorem recover (alphabet : Alphabet rank) (cover : ∀ i, i ∈ is)
    {σ} (ok : Accepts σ (compile U tips mono is D C)) :
    Answers D C (inst (tuple U tips (fun x => σ (.inl x)))) := by
  obtain ⟨u,v,diff⟩ := two mono alphabet
  apply (answers_iff U tips _ mono D C (fun _ => [])).mpr
  intro i
  unfold compile at ok
  exact (correct u v diff (closed U tips mono _) (closed U tips mono _)
    (by simp [rows]) _ _).mp (extract cover ok i)

def decode (U : Fin n → Prop) [DecidablePred U] (tips : Tips rank n)
    (σ : Variables (Fin n) I → List (Letter rank)) :=
  Decision.Finite.emit U (tuple U tips (fun x => σ (.inl x)))

theorem decode_ok (alphabet : Alphabet rank) (cover : ∀ i, i ∈ is)
    {σ} (fresh : admissible U tips) (ok : Accepts σ (compile U tips mono is D C)) :
    JCA.Valid U (decode U tips σ) ∧ Answers D C (projects (decode U tips σ)) := by
  have legal := (test_iff U tips (fun x => σ (.inl x))).mp fresh
  unfold decode
  rw [Decision.Finite.emit_eq _ _ legal,(presentation_exact _ _).eq]
  exact ⟨presentation_valid _ _ legal,recover alphabet cover ok⟩

end JCA.Monadic
