import JCA.RationalTransfer.Transfer
import JCA.RationalReplay.Guarded
import JCA.Instance.Control

/- Negative control for the transfer. Interpret the original two packed
   binary implications over rational trees, with no monitor attached. -/
namespace JCA.RationalTransfer.Collapse
open Binary Binary.Problem BinaryJCA.OneConstant

abbrev T := Rational.Tree Signature.arity

variable {V : Type}

def read (v : V → T) (t : Bin V) : T := Rational.eval v (Signature.embed t)

def Rooted (p : Bin V) := ∀ x, p ≠ .hole x

def pinOf : Bin V → RationalReplay.Pin Signature.arity V
  | .fork l r => ⟨true,fun i => if i.val = 0 then Signature.embed l else Signature.embed r⟩
  | _ => ⟨false,fun i => nomatch i⟩

theorem pinOf_val {t : Bin V} (h : Rooted t) (v : V → T) :
    (pinOf t).val v = read v t := by
  cases t with
  | hole x => exact (h x rfl).elim
  | a | b =>
    unfold read
    simp only [Signature.embed,Rational.eval,RationalReplay.Pin.val,pinOf]
    apply congrArg (Rational.Tree.node (rank := Signature.arity) false)
    funext i; exact nomatch i
  | fork => rfl

theorem feedback {xs : List V} (all : ∀ x, x ∈ xs) (eqs : V → Bin V)
    (guard : ∀ x, Rooted (eqs x)) : ∃ v, ∀ x, v x = read v (eqs x) := by
  obtain ⟨v,h⟩ := RationalReplay.guarded_exists xs all (fun x => pinOf (eqs x))
  exact ⟨v, fun x => (h x).trans (pinOf_val (guard x) v)⟩

theorem congr_fork {v : V → T} {lhs rhs c d : Bin V}
    (left : read v lhs = read v c) (right : read v rhs = read v d) :
    read v (.fork lhs rhs) = read v (.fork c d) := by
  unfold read at *
  rw [Signature.embed,Signature.embed,Rational.eval,Rational.eval]
  apply congrArg
  funext i
  split <;> assumption

theorem packed {A : Type} (xs : List A) (eqs : A → Binary.Eqn V) (v : V → T)
    (h : ∀ a, read v (eqs a).1 = read v (eqs a).2) :
    Rational.Holds (Signature.translate [bundle (xs.map eqs)]) v := by
  intro e he
  obtain rfl := List.mem_singleton.mp he
  clear he
  change read v (pack ((xs.map eqs).map Prod.fst)) =
    read v (pack ((xs.map eqs).map Prod.snd))
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,List.map_cons,List.map_cons,pack,pack]
    exact congr_fork (congr_fork rfl (h x)) ih

variable {G I H : Type} {L : Layout (G ⊕ I)} {R : Problem L H}
    [DecidableEq I] (E : R.Index)

/-- Give both proof coordinates the very same right side. Their common
    value is its own tail. A data coordinate can be the atom. -/
def assignment (b : Bool) : R.Var → Bin R.Var
  | .inl (.inl _) => .a
  | .inl (.inr (i,_)) => (R.conclusionEq (R.group i) i).2
  | .inr s => (E.plan.premiseEq b s).2

theorem rooted (b : Bool) (x : R.Var) : Rooted (assignment E b x) := by
  intro v
  rcases x with (d|⟨i,c⟩)|s
  · intro h; cases h
  · simp only [assignment,conclusionEq,if_true,cell,suffix]
    cases L.m - 0 <;> intro h <;> cases h
  · simp only [assignment,Plan.premiseEq,Plan.openValue]
    split
    · intro h; cases h
    · split <;> intro h <;> cases h

theorem activate (b : Bool) :
    ∃ v, Rational.Holds (E.D b) v ∧ ∀ row, Rational.Holds (E.C row) v := by
  obtain ⟨v,h⟩ := feedback E.variables.complete (assignment E b) (rooted E b)
  refine ⟨v,?_,?_⟩
  · exact packed E.slots.items (E.plan.premiseEq b) v (fun s => h (.inr s))
  · intro row
    apply packed E.goals.items (R.conclusionEq row) v
    intro i
    by_cases eq : R.group i = row
    · subst row
      exact h (.inl (.inr (i,true)))
    · simp only [conclusionEq,if_neg eq]
      exact (h (.inl (.inr (i,true)))).trans (h (.inl (.inr (i,false)))).symm

/-- Even the conjunction of both conclusions, without private variables,
    answers every output of the original binary reduction over rational trees. -/
theorem universal (b : Bool) :
    RationalReplay.Satisfies (E.D b) (E.C b)
      (Rational.Holds (E.C false ++ E.C true)) := by
  constructor
  · obtain ⟨v,pre,h⟩ := activate E b
    refine ⟨v,?_,pre⟩
    exact fun e m => (List.mem_append.mp m).elim (h false e) (h true e)
  · intro v both _ e mem
    apply both
    cases b
    · exact List.mem_append_left _ mem
    · exact List.mem_append_right _ mem

end JCA.RationalTransfer.Collapse

namespace JCA.RationalTransfer.Collapse
open Binary Binary.Problem

variable {G I H : Type} {L : Layout (G ⊕ I)} {R : Problem L H}
    [DecidableEq I] (E : R.Index)

def HasRationalAnswer :=
  ∃ (B : Type) (A : Constraint Signature.arity (R.Var ⊕ B)),
    ∀ b, RationalReplay.Satisfies (E.D b) (E.C b) (Rational.projects A)

theorem collapse : HasRationalAnswer E := by
  let A : Constraint Signature.arity (R.Var ⊕ Empty) :=
    (E.C false ++ E.C true).map (Eqn.map (Pattern.hole ∘ Sum.inl))
  have same : Rational.projects A = Rational.Holds (E.C false ++ E.C true) := by
    funext v
    apply propext
    simp only [Rational.projects,A,Rational.holds_map,Function.comp_apply,
      Rational.eval,Sum.elim_inl]
    exact ⟨fun ⟨_,h⟩ => h,fun h => ⟨Empty.elim,h⟩⟩
  exact ⟨Empty,A,by rw [same]; exact universal E⟩

/-- The two goals demand x = a and x = b with distinct constants and
    no hypotheses. Their packed finite reduction has a rational answer
    and no finite answer. The old-coordinate criterion rejects it. -/
theorem negative :
    HasRationalAnswer (Control.table false) ∧
    (¬ HasAnswer (Control.table false).D (Control.table false).C) ∧
    ¬ Witness (Control.table false) := by
  have no := Control.no_common_answer
  rw [(Control.table false).reduce_iff (Control.atom false)] at no
  rw [transfer _ (Control.atom false),(Control.table false).reduction (Control.atom false)]
  exact ⟨collapse _,no,no⟩

end JCA.RationalTransfer.Collapse
