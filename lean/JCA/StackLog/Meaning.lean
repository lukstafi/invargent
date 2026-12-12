import JCA.StackLog.Parse

namespace JCA.StackLog
open Chains Stacks
variable {Q A : Type}

variable (M : List (Edge Q A)) (z : Config Q A)

def Next (s t : Log M) :=
  ∃ x y, Step M x y ∧ s = record M x ∧ t = record M y

def Aligned (s t : Log M) :=
  ∀ x, s = .fork (record M x) t → Stacks.Run M x z

def Add (m : Op A) (P : Log M → Log M → Prop) (s t : Log M) :=
  ∀ a b, m.Step a b → P (.fork s (word M a)) (.fork t (word M b))

def Meaning (s t : Log M) : Kind M → Prop
  | .letter a => s = .leaf (.symbol a) ∧ t = .leaf (.symbol a)
  | .raw => s = t
  | .column m => ∃ a b, m.Step a b ∧ s = word M a ∧ t = word M b
  | .first i => Add M (left (M.get i)) (Add M (right (M.get i)) (Next M)) s t
  | .second i => Add M (right (M.get i)) (Next M) s t
  | .step => Next M s t
  | .trace => Aligned M z s t
  | .accept | .bad => True

theorem single (t : Token M) :
    Meaning M z (image M z false t) (image M z true t) (start M t) := by
  cases t with
  | move m =>
    cases m with
    | stay => exact ⟨[],[],rfl,rfl,rfl⟩
    | empty => exact ⟨[],[],⟨rfl,rfl⟩,rfl,rfl⟩
    | push a => exact ⟨[],[a],rfl,rfl,rfl⟩
    | pop a => exact ⟨[a],[],rfl,rfl,rfl⟩
  | use i =>
    intro a c h b d k
    exact ⟨⟨(M.get i).src,a,b⟩,⟨(M.get i).tgt,c,d⟩,
      ⟨M.get i,List.get_mem ..,(step_iff ..).mpr ⟨rfl,rfl,h,k⟩⟩,rfl,rfl⟩
  | stop =>
    intro x h
    have eq : z = x := record_inj M (Data.fork.inj h).1
    rw [eq]
    exact .refl _
  | symbol => exact ⟨rfl,rfl⟩
  | _ => rfl

theorem align {s t u v : Log M} (step : Next M s t) (tail : Aligned M z u v) :
    Aligned M z (.fork s u) (.fork t v) := by
  obtain ⟨x,y,h,rfl,rfl⟩ := step
  intro w eq
  have id := record_inj M (Data.fork.inj eq).1
  subst w
  exact .cons h (tail y (Data.fork.inj eq).2)

theorem word_snoc (w : List A) (a : A) :
    word M (w ++ [a]) = .fork (.leaf (.symbol a)) (word M w) := by
  suffices ∀ t, extend M (w ++ [a]) t = .fork (.leaf (.symbol a)) (extend M w t) from this _
  induction w with
  | nil => intro; rfl
  | cons _ _ ih => exact fun _ => ih _

theorem preserve {m : Op A} {x y : List A} (h : m.Step x y) (hn : m ≠ .empty) (a : A) :
    m.Step (x ++ [a]) (y ++ [a]) := by
  cases m <;> simp_all [Op.Step]

end JCA.StackLog
