import JCA.RationalCode.Compact.Generated
import JCA.RationalReplay
import JCA.Instance.Enumeration

namespace JCA.RationalCode.Compact.Code
open RationalReplay
variable {S Q X : Type} {r : S → Nat} (c : Code r)
  {p l u : Q → Pin r X} {C D : Constraint r (Q ⊕ X)}

private theorem after_sum {A B : Type} (f : A → B) (l : Q → A) (u : X → A) :
    f ∘ Sum.elim l u = Sum.elim (f ∘ l) (f ∘ u) := by
  funext i
  cases i <;> rfl

theorem encode_row {v : X → Rational.Tree r} (h : Row p C v) :
    Row (c.pin ∘ p) (c.equations C) (c.encode ∘ v) := by
  simp only [Row,equations,Rational.Holds,List.forall_mem_map,← encode_port,← after_sum,
    eval_encode]
  exact fun e he => congrArg c.encode (h e he)

theorem decode_row {v : X → T} (h : Row (c.pin ∘ p) (c.equations C) v) :
    Row p C (c.decode ∘ v) := by
  intro e he
  have eq := congrArg c.decode (h _ (List.mem_map.mpr ⟨e,he,rfl⟩))
  simpa only [decode_eval,after_sum,decode_port] using eq

theorem separated
    (sep : ∀ v w i j, ports l v i = ports l v j → ports u w i = ports u w j → i = j)
    (v w : X → T) (i j : Q)
    (h : ports (c.pin ∘ l) v i = ports (c.pin ∘ l) v j)
    (k : ports (c.pin ∘ u) w i = ports (c.pin ∘ u) w j) : i = j := by
  apply sep (c.decode ∘ v) (c.decode ∘ w)
  · rw [← decode_port]
    exact congrArg c.decode h
  · rw [← decode_port]
    exact congrArg c.decode k

/-- The source signature needs an injective numbering, a constant and
    a two-colouring that separates slot heads. Nonconstant constructors
    may have either colour. -/
theorem transfer (qs : Binary.Cover Q) (xs : Binary.Cover X)
    (opp : ∀ q, c.phase (l q).head ≠ c.phase (u q).head)
    (sep : ∀ v w i j, ports l v i = ports l v j → ports u w i = ports u w j → i = j) :
    Answer qs.items (c.pin ∘ l) (c.pin ∘ u) (c.equations C) (c.equations D) ↔
    Answer qs.items l u C D := by
  constructor
  · intro yes
    obtain ⟨v,w,h,k,g⟩ := forward .zero rfl qs.items xs.items qs.complete xs.complete
      (fun q e => opp q (Letter.bin.inj e)) (c.separated sep) yes
    refine converse_generated _ _ qs.complete xs.complete (c.decode_row h) (c.decode_row k) ?_
    intro x
    rw [← decode_port,← decode_port]
    exact c.decode_generated (keyed c l _) (keyed c u _) (g x)
  · intro yes
    obtain ⟨v,w,h,k,g⟩ := forward c.base c.nullary qs.items xs.items qs.complete xs.complete
      (fun q e => opp q (congrArg c.phase e)) sep yes
    refine converse_generated _ _ qs.complete xs.complete (c.encode_row h) (c.encode_row k) ?_
    intro x
    rw [← encode_port,← encode_port]
    exact c.encode_generated (g x)

end JCA.RationalCode.Compact.Code
