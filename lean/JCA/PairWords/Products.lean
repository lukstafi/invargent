import JCA.PairWords.Trace
import JCA.PairWords.Extract

namespace JCA.PairWords
open Words Wire
variable {S A : Type} {rank : S → Nat} {m k : Nat}
    {s : Signature rank} {b : Letter rank}
    {f : A → Nat} {gs : Fin k → Gate A (Fin m)} {v : Wire (extent m k) → Tree rank}
    {w : Group m k → Word rank} {u : Group m k → Tree rank}
    (c : Protocol s b f gs v u) (read : Read s b v w)
    (ne : s.g ≠ b)
include c read ne

theorem result_eq (j : Fin k) (u : Word rank)
    (eq : applyWord u (special s b j.val) = out (m := m) v j 2) :
    u = w (cell m j 2) := by
  obtain ⟨a,ha,t⟩ := menu s b c read j 2 0
  rw [out,t] at eq
  obtain ⟨z,hz⟩ := tailEq (s := s) (b := b) (v := v) ha (gateEnd c read ne j 2)
  have same := eq
  rw [hz,← apply_append] at same
  have e := unique s b ne (x := .gate j.val) (u := u) same
  subst a
  rw [selected,lead c _ (by decide)] at eq
  exact right_cancel _ eq

theorem product (j : Fin k) (eq : out (m := m) v j 0 = out (m := m) v j 2) :
    w (cell m j 0) ++ w (cell m j 1) = w (cell m j 2) := by
  obtain ⟨a,ha,t⟩ := menu s b c read j 0 0
  obtain ⟨d,hd,u⟩ := menu s b c read j 2 0
  rw [out,out,t,u] at eq
  obtain ⟨x,hx⟩ := tailEq (s := s) (b := b) (v := v) ha (gateEnd c read ne j 0)
  obtain ⟨z,hz⟩ := tailEq (s := s) (b := b) (v := v) hd (gateEnd c read ne j 2)
  have same := eq
  rw [hx,hz,← apply_append,← apply_append] at same
  have e := unique s b ne same
  subst d
  rw [shared (by decide) ha hd,selected,selected,lead c j (r := 2) (by decide)] at eq
  have left : leading (m := m) v j 0 = applyWord (w (cell m j 1)) (special s b j.val) :=
    (c.useY j).trans (rightValue c read ne j)
  rw [left,← apply_append] at eq
  exact right_cancel _ eq

theorem arithmetic (j : Fin k) :
    let x := w (cell m j 0)
    let u := w (cell m j 1)
    let z := w (cell m j 2)
    match gs j with
    | .unit _ => [] = z
    | .letter a .. => Code.letter s b f a ++ u = z
    | .copy .. => u = z
    | .product .. => x ++ u = z := by
  have test := c.test j
  cases e : gs j <;> simp only [e,Equal,compare,Pattern.eval,Pattern.eval_lift,eval_spell] at test
  · exact result_eq c read ne j [] test
  · rename_i a _ _
    apply result_eq c read ne j
    rw [apply_append,← rightValue c read ne]
    exact test
  · exact product c read ne j test
  · apply result_eq c read ne j
    rw [← rightValue c read ne]
    exact test

theorem solutions (inj : ∀ {x y}, f x = f y → x = y) (j : Fin k) :
    (gs j).Holds (fun i => Code.decode s b f (w (base k i))) := by
  have g := arithmetic c read ne j
  have sep := starts c read ne j
  rw [transfer c read ne j 1 (by decide)] at sep
  simp only [transfer c read ne j 0 (by decide),transfer c read ne j 1 (by decide),
    transfer c read ne j 2 (by decide)] at g
  cases e : gs j <;> simp [e,home,source,left,right,result,Gate.Holds] at sep g ⊢
  · rw [g,Code.decode_nil]
  · rw [← g,Code.letter_separated s b f ne inj _ _ sep]
  · rw [← g,Code.decode_separated s b f ne _ _ sep]
  · rw [g]

end JCA.PairWords
