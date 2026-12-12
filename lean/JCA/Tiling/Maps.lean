import JCA.Tiling.Ports

namespace JCA.Tiling
open TwoObservations TwoObservations.Tree

variable {X Y Z S T E C A B : Type}

theorem observe_comp (f : X → Tree Y) (g : Y → Tree Z) (t : Tree X) :
    observe g (observe f t) = observe (fun x => observe g (f x)) t := by
  induction t <;> simp_all [observe]

def Only (allowed : X → Prop) : Tree X → Prop
  | .atom => False
  | .label x => allowed x
  | .fork l r => Only allowed l ∧ Only allowed r

theorem only_of_typed {a : X → Prop} {d : Nat} {t : Tree X} (h : Typed a d t) :
    Only a t := by
  induction h with
  | leaf h => exact h
  | node _ _ ih jh => exact ⟨ih,jh⟩

theorem only_perfect {a : X → Prop} {x : X} {n : Nat} (h : Only a (perfect x n)) : a x := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih h.1

namespace Net
variable (N : Net S T E C A B)

/-- A copy brings the pair back to its source alphabet. A map sends
    the pair to its destination (one tile or two sibling tiles). -/
def dest (e : E) (mapIt : Bool) : Id N :=
  if mapIt then .target (N.target e) else .source (N.source e)

def move (e : E) (mapIt : Bool) : N.Input → Tree N.Input
  | .raw (.privateCopy _ a) =>
    if mapIt then N.mapped e a else .label (.raw (.source (N.source e) a))
  | _ => .atom

def applyMap (e : E) : N.Input → Tree N.Input
  | .raw (.source _ a) => N.mapped e a
  | _ => .atom

variable {N}

theorem no_target (s : S) (e : E) (a : A) :
    ¬ Only (N.color (.source s)) (N.mapped e a) := by
  unfold mapped
  split <;> simp [Only,paint,color,permits]

theorem not_shared (e : E) (b : Bool) (c : Ink N)
    (left : N.permits (.privateCopy e) c) :
    ¬ N.permits (N.dest e b) c := by
  cases c <;> cases b <;> simp_all [dest,permits]

/-- Among all input names with a private color on the left, exactly
    the intended port also has the required alphabet on the right. -/
theorem port_forced (e : E) (b : Bool) (h : N.Input)
    (left : Only (N.color (.privateCopy e)) (N.view false h))
    (right : Only (N.color (N.dest e b)) (N.view true h)) :
    ∃ (a : A) (ok : N.allowed (N.source e) a), h = .transfer e a ok b := by
  cases h with
  | raw c => exact (not_shared e b c left right).elim
  | reg k j n =>
    rw [view] at left
    split at left
    · exact left.elim
    · exact (only_perfect left).elim
  | check k j c ok =>
    cases eq : k.side <;> simp [view,eq,Only,marker,color] at left right
  | transfer f a ok d =>
    have eq := (show e = f ∧ N.allowed (N.source e) a from left).1
    subst f
    cases b <;> cases d
    · exact ⟨a,ok,rfl⟩
    · exact (no_target _ _ _ right).elim
    · exact right.elim
    · exact ⟨a,ok,rfl⟩

theorem forced (e : E) (b : Bool) (t : Tree N.Input)
    (left : Only (N.color (.privateCopy e)) (observe (N.view false) t))
    (right : Only (N.color (N.dest e b)) (observe (N.view true) t)) :
    observe (N.view true) t = observe (N.move e b) (observe (N.view false) t) := by
  induction t with
  | atom => exact left.elim
  | label h =>
    obtain ⟨a,ok,rfl⟩ := port_forced e b h left right
    rfl
  | fork l r ih jh =>
    simp only [observe, ih left.1 right.1, jh left.2 right.2]

theorem compose_move (e : E) (p : Tree N.Input) :
    observe (N.applyMap e) (observe (N.move e false) p) = observe (N.move e true) p := by
  rw [observe_comp]
  congr 1
  funext h
  cases h with
  | raw c => cases c <;> rfl
  | _ => rfl

/-- The same private array must be used for the two ports. Distinct
    transfers may share a destination alphabet. Their private colors
    still force the right image at every address. -/
theorem genuine (e : E) (p : Tree N.Input) (outputs : Bool → Tree N.Input)
    (stored : Id N → Tree N.Input)
    (typed : ∀ k, Typed (N.color k) (N.depth k) (stored k))
    (privateArray : p = stored (.privateCopy e))
    (left : ∀ b, observe (N.view false) (outputs b) = p)
    (right : ∀ b, observe (N.view true) (outputs b) = stored (N.dest e b)) :
    observe (N.applyMap e) (stored (.source (N.source e))) = stored (.target (N.target e)) := by
  have correct (b) : stored (N.dest e b) = observe (N.move e b) p := by
    rw [← right, ← left b]
    apply forced
    · rw [left,privateArray]
      exact only_of_typed (typed _)
    · rw [right]
      exact only_of_typed (typed _)
  change observe _ (stored (N.dest e false)) = stored (N.dest e true)
  rw [correct,correct,compose_move]

end Net
end JCA.Tiling
