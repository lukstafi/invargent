import JCA.RationalTransfer.Binary

namespace JCA.RationalTransfer
open Binary Binary.Problem RationalTrees RationalReplay

variable {X G I H : Type} {L : Layout (G ⊕ I)} {R : Problem L H}

def asPin : Bin X → Pin (arity (X := X)) X
  | .fork l r => ⟨.fork,fun i => if i.val = 0 then expr l else expr r⟩
  | _ => ⟨.atom,fun i => nomatch i⟩

theorem pin_fork (l r : Bin X) (v : X → T X) :
    (asPin (.fork l r)).val v = fork (run v l) (run v r) := by
  simp only [asPin,Pin.val,fork]
  apply congrArg (Rational.Tree.node (rank := arity (X := X)) .fork)
  funext i
  change Rational.eval v (if i.val = 0 then _ else _) = if i.val = 0 then _ else _
  split <;> exact eval_expr _ _

theorem pin_atom (v : X → T X) : (asPin .a).val v = atom := by
  simp only [asPin,Pin.val,atom]
  apply congrArg (Rational.Tree.node (rank := arity (X := X)) .atom)
  funext i; exact nomatch i

/-- The expressions for the slot pins depend only on the ordinary
    coordinates. No slot occurs on a right-hand side. -/
def vars (R : Problem L H) : R.Tuple (Coord H I) where
  coord := .hole
  slot _ := .a

variable [DecidableEq I] (E : R.Index)

def pin (b : Bool) (s : R.Slot) : Pin (arity (X := Coord H I)) (Coord H I) :=
  asPin (E.plan.openValue b (vars R) s)

theorem head (b : Bool) (s : R.Slot) :
    (pin E b s).head = if R.group s.owner = b then .atom else .fork := by
  unfold pin Plan.openValue
  split
  · rfl
  · split <;> rfl

theorem heads (s : R.Slot) : (pin E false s).head ≠ (pin E true s).head := by
  rw [head,head]
  cases R.group s.owner <;> simp

theorem port_val (b : Bool) (v : Coord H I → T (Coord H I)) (s : R.Slot) :
    ports (pin E b) v s = run v (E.plan.openValue b (vars R) s) := by
  unfold ports pin Plan.openValue
  split
  · exact pin_atom _
  · split <;> exact pin_fork _ _ _

theorem hasAtom (b : Bool) (v : Coord H I → T (Coord H I)) (s : R.Slot) :
    HasAtom (ports (pin E b) v s) := by
  rw [port_val,Plan.openValue]
  split
  · exact .atom
  · split
    · exact .left (.right (.right .atom))
    · exact .left .atom

def expected (R : Problem L H) (b : Bool) (i : I) : Bin (Coord H I) :=
  let A := vars R
  if R.group i = b then cell L i (encode L A.inputs (R.lhs i)) (A.proofAt i false)
  else A.proofAt i false

def conclusion (b : Bool) : Constraint (arity (X := Coord H I)) (R.Slot ⊕ Coord H I) :=
  E.goals.items.map fun i =>
    ⟨.hole (.inr (.inr (i,true))), (expr (expected R b i)).sub (fun x => .hole (.inr x))⟩

theorem row_iff (b : Bool) (v : Coord H I → T (Coord H I)) :
    RationalReplay.Row (pin E b) (conclusion E b) v ↔
      ∀ i, v (.inr (i,true)) = run v (expected R b i) := by
  simp only [RationalReplay.Row,Rational.Holds,conclusion,List.forall_mem_map,
    E.goals.complete,true_implies,Rational.eval_sub,Rational.eval,Sum.elim_inr,eval_expr]

/-- Two observations of all ordinary coordinates. Every observed tree
    is finite over the original alphabet. The same finite term produces
    both observations of a coordinate from the slot values. -/
def Witness :=
  ∃ v w, (∀ x, Old (v x)) ∧ (∀ x, Old (w x)) ∧
    RationalReplay.Row (pin E false) (conclusion E false) v ∧
    RationalReplay.Row (pin E true) (conclusion E true) w ∧
    ∀ x, GeneratedF (ports (pin E false) v) (ports (pin E true) w) (v x) (w x)

end JCA.RationalTransfer

namespace JCA.RationalTransfer
open Binary Binary.Problem RationalTrees RationalReplay JCA.BinaryMarker

variable {G I H : Type} {L : Layout (G ⊕ I)} {R : Problem L H}
  [DecidableEq I] (E : R.Index)

def other (s : R.Slot) :=
  if s.patch then patched s.edge.mode [s.edge.openTail (vars R).inputs]
      (E.plan.openMark (vars R) s)
  else E.plan.openMark (vars R) s

theorem other_ne_atom (v : Coord H I → T (Coord H I)) (s : R.Slot) :
    run v (other E s) ≠ atom := by
  unfold other
  split <;> exact Ne.symm (atom_ne_fork _ _)

theorem marker_inj (v : Coord H I → T (Coord H I)) {s t : R.Slot}
    (e : run v (E.plan.openMark (vars R) s) = run v (E.plan.openMark (vars R) t)) :
    s.edgeId = t.edgeId := by
  have tags := (fork_inj (fork_inj (fork_inj e).2).2).1
  rw [run_const,run_const] at tags
  exact E.plan.injective (lift_one (E.plan.single _) (E.plan.single _) tags)

/-- Identifiers remain visible even with infinite payloads. Equality of
    two patched templates forces equality of their editable leaves. -/
theorem other_inj (v : Coord H I → T (Coord H I)) {s t : R.Slot}
    (e : run v (other E s) = run v (other E t)) : s = t := by
  obtain ⟨i,u,p⟩ := s
  obtain ⟨j,w,q⟩ := t
  cases p <;> cases q <;> simp only [other, if_true, Bool.false_eq_true,if_false] at e
  · have h := marker_inj E v e
    cases h; rfl
  · exact (atom_ne_fork _ _ (fork_inj e).1).elim
  · exact (atom_ne_fork _ _ (fork_inj e).1.symm).elim
  · have h := marker_inj E v (fork_inj (fork_inj (fork_inj e).1).2).1
    cases h; rfl

theorem other_at (b : Bool) (v : Coord H I → T (Coord H I)) {s t : R.Slot}
    (ne : R.group s.owner ≠ b) (e : ports (pin E b) v s = ports (pin E b) v t) :
    s = t := by
  rw [port_val,port_val,Plan.openValue,Plan.openValue,if_neg ne] at e
  by_cases h : R.group t.owner = b
  · rw [if_pos h] at e
    exact (other_ne_atom E v s e).elim
  · rw [if_neg h] at e
    exact other_inj E v e

theorem distinct (v w : Coord H I → T (Coord H I)) {s t : R.Slot}
    (left : ports (pin E false) v s = ports (pin E false) v t)
    (right : ports (pin E true) w s = ports (pin E true) w t) : s = t := by
  by_cases h : R.group s.owner = false
  · exact other_at E true w (by rw [h]; decide) right
  · exact other_at E false v h left

end JCA.RationalTransfer
