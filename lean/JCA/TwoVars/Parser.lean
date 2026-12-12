import JCA.TwoVars.ParserTable

namespace JCA.TwoVars
open Chains TwoRigid Stacks

variable {Q A : Type} (M : List (Edge Q A)) (qs : Binary.Cover Q) (as : Binary.Cover A)
  [DecidableEq A]

theorem eval_paint (i : Hue) (t : StackLog.Log M) :
    (Recognizer M qs as).eval (paint M i t) = .block i (StackLog.parse M t) := by
  induction t with
  | leaf => rfl
  | fork l r ih jh =>
    change combine M ((Recognizer M qs as).eval (paint M i l))
      ((Recognizer M qs as).eval (paint M i r)) = _
    rw [ih,jh,combine,if_pos rfl]
    rfl

theorem recover_block {s : Data (Ink M)} {i : Hue} {k : StackLog.Kind M}
    (h : (Recognizer M qs as).eval s = .block i k) :
    ∃ t, s = paint M i t ∧ StackLog.parse M t = k := by
  induction s generalizing k with
  | leaf a =>
    rcases a with ⟨j,c⟩|j
    · cases h
      exact ⟨.leaf c,rfl,rfl⟩
    · contradiction
  | fork l r ih jh =>
    obtain ⟨a,b,u,v,rfl⟩ := combine_block M (l := (Recognizer M qs as).eval l)
      (r := (Recognizer M qs as).eval r) h
    obtain ⟨s,rfl,rfl⟩ := ih u
    obtain ⟨t,rfl,rfl⟩ := jh v
    exact ⟨.fork s t,rfl,rfl⟩

/-- Every accepted tree ends at an explicit terminal. Each preceding
    column is a uniformly painted step and advances the colour once. -/
theorem recognize (s : Data (Ink M)) (i : Hue) :
    (Recognizer M qs as).eval s = .tape i ↔ Tape M i s := by
  constructor
  · intro h
    induction s generalizing i with
    | leaf a =>
      rcases a with ⟨j,c⟩|j
      · contradiction
      · cases h
        exact .stop _
    | fork l r _ jh =>
      obtain ⟨a,b⟩ := combine_tape M (l := (Recognizer M qs as).eval l)
        (r := (Recognizer M qs as).eval r) h
      obtain ⟨t,rfl,e⟩ := recover_block M qs as a
      exact .cell i t e (jh _ b)
  · intro h
    induction h with
    | stop => rfl
    | @cell i t u h _ ih =>
      change combine M ((Recognizer M qs as).eval (paint M i t))
        ((Recognizer M qs as).eval u) = _
      rw [eval_paint,h,ih,combine,if_pos rfl]

end JCA.TwoVars
