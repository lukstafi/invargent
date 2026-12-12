import JCA.RationalCode.Compact.Shape
import JCA.RationalCode.Compact.Eval

namespace JCA.RationalCode.Compact.Code
open BinaryCode RationalReplay
variable {S X Q : Type} {r : S → Nat} (c : Code r)

def Valid (t : T) := ∃ p, t = c.value p

def fallback : Branch r T := ⟨c.base,fun i => nomatch (c.nullary ▸ i : Fin 0)⟩

noncomputable def step (t : T) : Branch r T := by
  classical
  exact if h : c.Valid t then h.choose else c.fallback

theorem step_value (p : Branch r T) : c.step (c.value p) = p := by
  have yes : c.Valid (c.value p) := ⟨p,rfl⟩
  rw [step,dif_pos yes]
  exact c.value_inj yes.choose_spec.symm

noncomputable def decoder : Decoder arity r where
  step := c.step
  below := by
    intro t
    by_cases h : c.Valid t
    · obtain ⟨p,rfl⟩ := h
      rw [step_value]
      exact c.value_below p
    · rw [step,dif_neg h]
      intro i
      exact nomatch (c.nullary ▸ (i : Fin (r c.base)) : Fin 0)

noncomputable def decode := c.decoder.decode

theorem unfold_decode (t : T) : c.decode t = Rational.Tree.node (c.step t).1
    (fun i => c.decode ((c.step t).2 i)) := Decoder.unfold c.decoder t

theorem decode_node (f : S) (a : Fin (r f) → T) :
    c.decode (c.node tree f a) = Rational.Tree.node f (c.decode ∘ a) := by
  change c.decode (c.value ⟨f,a⟩) = _
  rw [unfold_decode,step_value]
  rfl

theorem decode_fallback {x y : T} (hx : ¬ c.Valid x) (hy : ¬ c.Valid y) :
    c.decode x = c.decode y := by
  rw [unfold_decode,unfold_decode c y,step,step,dif_neg hx,dif_neg hy]

theorem decode_eval (v : X → T) (t : Pattern r X) :
    c.decode (Rational.eval v (c.term t)) = Rational.eval (c.decode ∘ v) t := by
  induction t with
  | hole => rfl
  | node f a ih =>
    rw [eval_term,decode_node,Rational.eval]
    simp only [Function.comp_def,ih]

theorem decode_port (p : Q → Pin r X) (v : X → T) :
    c.decode ∘ ports (c.pin ∘ p) v = ports p (c.decode ∘ v) := by
  funext q
  exact c.decode_eval v (p q).term

end JCA.RationalCode.Compact.Code
