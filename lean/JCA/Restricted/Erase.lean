import JCA.Restricted.Force

namespace JCA.Restricted.Tagged
open Binary.Signature Pattern Branching Programs

variable {t : Binary.Raw} {X Y : Type} (P : Program (Tagged.rank t) X)

/-- Forget all auxiliary tags and their contents. -/
def erase : Frames P.rank arity where
  frame
    | .original (.inl b) => node b hole
    | _ => leaf

theorem original (q : Term Y) : (erase P).term ((pad P).pad.term q) = q := by
  have undo (q : Term Y) :
      (erase P).term (P.extend.term ((old t).term q)) = q := by
    induction q with
    | hole => rfl
    | node b args ih =>
      simp only [old,Program.extend,erase,Frames.term,sub] at *
      exact congrArg _ (funext ih)
  rw [← old_eq,undo]

theorem image (u : T) : (erase P).tree ((pad P).pad.tree u) = u := by
  let q : Term Empty := lift u
  have one := (pad P).pad.eval_term q Empty.elim
  have two := (erase P).eval_term ((pad P).pad.term q) (fun x => (pad P).pad.tree (Empty.elim x))
  rw [one,original] at two
  simpa only [q,eval_lift] using two.symm

theorem projected {C : Constraint arity Y} {g : Y → P.Ty}
    (h : Holds ((pad P).pad.translate C) g) :
    Holds C (fun v => (erase P).tree (g v)) := by
  have id : (erase P).translate ((pad P).pad.translate C) = C := by
    clear h
    induction C with
    | nil => rfl
    | cons e es ih =>
      change (erase P).eqn ((pad P).pad.eqn e) ::
        (erase P).translate ((pad P).pad.translate es) = _
      simp [Frames.eqn,original,ih]
  exact id ▸ (erase P).holds h

theorem drop_mark (i : Bool) (v : Grid.V t) (q : P.Term Y) (θ : Y → T) :
    ((erase P).term (mark P i v q)).eval θ = atom := by
  simp only [mark,erase,Frames.term,leaf,sub,eval,atom]
  congr 1; funext j; exact nomatch j

theorem drop_key (i : Bool) (v : Grid.V t) (u : P.Ty) :
    (erase P).tree (key P i v u) = atom := by
  simp only [key,erase,Frames.tree,leaf,eval,atom]
  congr 1; funext j; exact nomatch j

end JCA.Restricted.Tagged
