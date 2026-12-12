import JCA.RationalCode.Rows

namespace JCA.RationalCode
open RationalTrees RationalReplay
variable {X Y Q : Type} [DecidableEq X] (xs : Binary.Cover X)
  {l r : Q → Pins.Form X Y} {C D : Constraint (arity (X := X)) (Q ⊕ Y)}

theorem distinct
    (separate : ∀ v w i j, ports l v i = ports l v j → ports r w i = ports r w j → i = j)
    (v w : Y → Rational.Tree rank) (i j : Q)
    (h : ports (pin xs ∘ l) v i = ports (pin xs ∘ l) v j)
    (k : ports (pin xs ∘ r) w i = ports (pin xs ∘ r) w j) : i = j := by
  apply separate (decode xs ∘ v) (decode xs ∘ w)
  · rw [← decode_ports]
    exact congrArg (decode xs) h
  · rw [← decode_ports]
    exact congrArg (decode xs) k

/-- Two-row answer existence survives the fixed alphabet encoding whenever
    each pair of slot roots stays different and the original slot pairs
    separate. The encoded valuations need not follow the coding convention. -/
theorem transfer (qs : Binary.Cover Q) (ys : Binary.Cover Y)
    (heads : ∀ q, head (l q).head ≠ head (r q).head)
    (separate : ∀ v w i j, ports l v i = ports l v j → ports r w i = ports r w j → i = j) :
    Answer qs.items (pin xs ∘ l) (pin xs ∘ r) (equations xs C) (equations xs D) ↔
    Answer qs.items l r C D := by
  constructor
  · intro yes
    obtain ⟨v,w,h,k,g⟩ := forward .atom rfl qs.items ys.items qs.complete ys.complete
      heads (distinct xs separate) yes
    refine converse_generated _ _ qs.complete ys.complete (decode_row xs h) (decode_row xs k) ?_
    intro y
    rw [← decode_ports,← decode_ports]
    exact decode_generated xs (fresh xs _) (fresh xs _) (g y)
  · intro yes
    obtain ⟨v,w,h,k,g⟩ := forward .atom rfl qs.items ys.items qs.complete ys.complete
      (fun q e => heads q (congrArg head e)) separate yes
    refine converse_generated _ _ qs.complete ys.complete (encode_row xs h) (encode_row xs k) ?_
    intro y
    rw [← encode_ports,← encode_ports]
    exact encode_generated xs (g y)

end JCA.RationalCode
