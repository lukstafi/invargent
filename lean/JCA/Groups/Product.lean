import JCA.Groups.Decode

namespace JCA.Groups
open Words Wire
variable {S : Type} {rank : S → Nat} {n : Nat}
    (s : Signature rank) (b : Letter rank)

structure Sample (w : Fin n → List (Letter rank)) (v : Wire n → Tree rank) : Prop where
  tagged : Holds (tags s b n) v
  out : ∀ i, ∃ j, v (y i 0) = applyWord (w i) (v (h i j))

namespace Sample
variable {s : Signature rank} {b : Letter rank} {w : Fin n → List (Letter rank)}
    {v : Wire n → Tree rank} (t : Sample s b w v)
include t

theorem data (i : Fin n) (pin : v (h i 0) = s.tip) :
    ∃ u : Port i, v (y i 0) = applyWord (w i) (applyWord (suffix s b i u) s.base) := by
  obtain ⟨u,e⟩ := t.out i
  refine ⟨u,?_⟩
  cases u using Fin.cases with
  | zero => rw [e,pin]; rfl
  | succ j =>
    rw [e,(tags_iff ..).mp t.tagged,suffix,if_neg (by simp)]

variable (ne : s.g ≠ b)
include ne

theorem product (i r q : Fin n) (apart : i ≠ q)
    (pinR : v (h r 0) = s.tip) (pinQ : v (h q 0) = s.tip)
    (connect : v (h i 0) = v (y r 0)) (eq : v (y i 0) = v (y q 0)) :
    w i ++ w r = w q := by
  obtain ⟨j,out⟩ := t.out i
  obtain ⟨u,goal⟩ := t.data q pinQ
  rw [out,goal] at eq
  cases j using Fin.cases with
  | succ j =>
    rw [(tags_iff ..).mp t.tagged] at eq
    exact (apart (separate s b ne _ _ _ _ _ _ eq)).elim
  | zero =>
    rw [connect] at eq
    by_cases same : r = q
    · subst r
      rw [goal,← apply_append] at eq
      exact right_cancel _ eq
    obtain ⟨l,source⟩ := t.data r pinR
    rw [source,← apply_append] at eq
    by_cases left : l.val = 0
    · by_cases right : u.val = 0
      · rw [suffix,if_pos left,suffix,if_pos right] at eq
        exact right_cancel _ eq
      · rw [show suffix s b q u = label s b q u.val from if_neg right] at eq
        exact (same (separate s b ne _ _ _ _ _ _ eq.symm).symm).elim
    · rw [show suffix s b r l = label s b r l.val from if_neg left] at eq
      exact (same (separate s b ne _ _ _ _ _ _ eq)).elim

end Sample
end JCA.Groups
