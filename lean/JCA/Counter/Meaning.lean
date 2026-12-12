import JCA.Counter.Parser

namespace JCA.Counter
variable {S : Type}

open Chains
variable (M : List (Edge S)) (z : Config S)

def Next (s t : Log M) :=
  ∃ x y, Step M x y ∧ s = record M x ∧ t = record M y

def Aligned (s t : Log M) :=
  ∀ x, s = .fork (record M x) t → Run M x z

def Add (m : Move) (P : Log M → Log M → Prop) (s t : Log M) :=
  ∀ a b, m.Step a b → P (.fork s (num M a)) (.fork t (num M b))

/-- The partial records state what happens for every legal pair of
    remaining counter values. A complete trace needs just one test,
    comparing the two readings shifted by one configuration. -/
def Meaning (s t : Log M) : Kind M → Prop
  | .tick => s = .leaf .zero ∧ t = .leaf .zero
  | .raw => s = t
  | .count m => ∃ a b, m.Step a b ∧ s = num M a ∧ t = num M b
  | .first i =>
    Add M (M.get i).a (Add M (M.get i).b (Add M (M.get i).c (Next M))) s t
  | .second i => Add M (M.get i).b (Add M (M.get i).c (Next M)) s t
  | .third i => Add M (M.get i).c (Next M) s t
  | .step => Next M s t
  | .trace => Aligned M z s t
  | .accept | .bad => True

theorem single (t : Token M) :
    Meaning M z (image M z false t) (image M z true t) (leaf M t) := by
  cases t with
  | move m =>
    cases m
    · exact ⟨0,0,rfl,rfl,rfl⟩
    · exact ⟨0,1,rfl,rfl,rfl⟩
    · exact ⟨1,0,rfl,rfl,rfl⟩
    · exact ⟨0,0,⟨rfl,rfl⟩,rfl,rfl⟩
  | instruction i =>
    intro a d h b e k c f l
    exact ⟨⟨(M.get i).src,a,b,c⟩,⟨(M.get i).tgt,d,e,f⟩,
      ⟨M.get i,List.get_mem ..,rfl,rfl,h,k,l⟩,rfl,rfl⟩
  | done =>
    intro x h
    have eq : z = x := record_injective M (Data.fork.inj h).1
    rw [eq]
    exact .refl _
  | zero => exact ⟨rfl,rfl⟩
  | _ => rfl

theorem align {s t u v : Log M} (step : Next M s t) (tail : Aligned M z u v) :
    Aligned M z (.fork s u) (.fork t v) := by
  obtain ⟨x,y,h,rfl,rfl⟩ := step
  intro w eq
  have id := record_injective M (Data.fork.inj eq).1
  subst w
  exact .cons h (tail y (Data.fork.inj eq).2)

end JCA.Counter
