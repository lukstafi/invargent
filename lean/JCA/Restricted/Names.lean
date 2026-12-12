import JCA.Restricted.Test
import JCA.Restricted.Focus

namespace JCA.Restricted.Tagged
open Binary Binary.Problem Binary.Signature Pattern Branching Programs

variable {G I H X : Type} {L : Layout (G ⊕ I)} {R : Problem L H}
    [DecidableEq H] [DecidableEq I] {E : R.Index} (l : I → Source L H)
    {A : Wide.Template H I} {t : Raw}

local notation "P" => program E A t
local notation "B" => Tagged.pad P
local notation "F" => Padding.pad B
local notation "D" => Padding.rows B E.D
local notation "C" => Padding.rows B (Fixed.C E l)

abbrev prev (E : R.Index) (A : Wide.Template H I) (t : Raw)
    (Q : Public R t → (program E A t).Term X) (v : R.Var) := Q (.inl v)

def Strong (E : R.Index) (A : Wide.Template H I) (t : Raw)
    (Q : Public R t → (program E A t).Term X) :=
  Accept (program E A t) Q ∧ Focused (program E A t) Q


variable {Q : Public R t → (program E A t).Term X} (ok : Strong E A t Q)
namespace Live

include ok

theorem witness (i : Bool) : ∃ θ, Pre E A t i (fun v => (Q v).eval θ) :=
  (((translated E A t Q).mp ok.1) i).1

theorem before : (B).Compatible E (prev E A t Q) := by
  intro i
  obtain ⟨θ,h⟩ := witness ok i
  exact ⟨θ,h.1⟩

theorem bare (v : Grid.V t) : ∃ x, Q (slot v) = hole x := by
  obtain ⟨θ,h⟩ := witness ok false
  obtain ⟨ρ,k⟩ := witness ok true
  have one := h.2 v
  have two := k.2 v
  cases e : Q (slot v) with
  | hole x => exact ⟨x,rfl⟩
  | node s args =>
    simp only [e,eval] at one two
    cases (Tree.node.inj one).1.symm.trans (Tree.node.inj two).1

noncomputable def name (v : Grid.V t) := (bare ok v).choose

theorem aux (v : Grid.V t) : Q (slot v) = hole (name ok v) :=
  (bare ok v).choose_spec

theorem tied_values {v w : Grid.V t} (same : name ok v = name ok w) :
    Q (value v) = Q (value w) := by
  obtain ⟨a,b,ha,pa,hb,pb,distinct⟩ := ok.2
  have eq {g : (P).Indices} {i : Bool} (h : inst Q g) (p : inst (intro P i) g) :
      g (value v) = g (value w) := by
    obtain ⟨θ,f⟩ := h
    obtain ⟨β,u⟩ := p
    have sat := (guard E A t i g).mpr ⟨β,(funext u).symm⟩
    have slots : g (slot v) = g (slot w) := by rw [f,f,aux ok,aux ok,same]
    rw [sat.2 v,sat.2 w] at slots
    exact (key_inj P slots).2.1
  exact distinct _ _ (eq ha pa) (eq hb pb)

/-- Different gates may choose the same parameter. Keep one rule per
    name. The two openings force agreement of the right hand sides. -/
def New := {x : X // ∃ v, name ok v = x}

noncomputable def rep (x : New ok) : Grid.V t := x.property.choose

theorem rep_eq (x : New ok) : name ok (rep ok x) = x.val := x.property.choose_spec

theorem checked (s : R.Slot) (θ : X → (P).Ty)
    (pre : Pre E A t (R.group s.owner) (fun v => (Q v).eval θ)) :
    θ ((before ok).name s) = (B).alphabet.base := by
  have e := (unpack_premise E F (B).pad_keeps _ _).mp pre.1 s
  change ((prev E A t Q) (.inr s)).eval θ = _ at e
  rw [(before ok).slot,(B).checked_rhs E.plan _ _ rfl] at e
  refine Eq.trans e ?_
  rw [Padding.null,eval,Padding.alphabet]
  congr 1; funext j; exact nomatch j

theorem separate (s : R.Slot) (v : Grid.V t) : (before ok).name s ≠ name ok v := by
  intro same
  obtain ⟨θ,h⟩ := witness ok (R.group s.owner)
  have one := checked ok s θ h
  rw [same] at one
  have two := h.2 v
  simp only [aux ok,eval,one] at two
  cases (Tree.node.inj two).1

noncomputable def defs (i : Bool) : Definitions (P).rank (R.Slot ⊕ New ok) X where
  name := Sum.elim (before ok).name Subtype.val
  unique := by
    rintro (s|v) (q|w) eq
    · exact congrArg _ ((before ok).unique eq)
    · exact (separate ok s _ (eq.trans (rep_eq ok w).symm)).elim
    · exact (separate ok q _ (eq.symm.trans (rep_eq ok v).symm)).elim
    · exact congrArg _ (Subtype.ext eq)
  rhs := Sum.elim ((before ok).rowDefs i).rhs (fun v =>
    mark P i (Q (value (rep ok v))) (Q (value (rep ok v))))
  depth θ x := (θ x).nodes
  decreases θ sat s x occ := by
    rw [sat]
    cases s with
    | inl s => exact (((B).rooted_rhs E.plan i s).sub (prev E A t Q)).shrinks occ θ
    | inr v =>
      have root : Rooted (mark P i (Q (value (rep ok v))) (Q (value (rep ok v)))) := ⟨_,_,rfl⟩
      exact root.shrinks occ θ

theorem equation (i : Bool) (θ : X → (P).Ty) :
    (defs ok i).Solves θ ↔ Pre E A t i (fun v => (Q v).eval θ) := by
  have old := (before ok).solves i θ
  change _ ↔ Holds (D i) (fun v => ((prev E A t Q) v).eval θ) ∧ _
  rw [← old]
  simp only [aux ok]
  constructor
  · intro h
    refine ⟨fun s => h (.inl s),fun v => ?_⟩
    let x : New ok := ⟨name ok v,v,rfl⟩
    have eq : Q (value (rep ok x)) = Q (value v) := tied_values ok (rep_eq ok x)
    refine Eq.trans (h (.inr x)) ?_
    change (mark P i (Q (value (rep ok x))) (Q (value (rep ok x)))).eval θ = _
    rw [key_eval,eq]
  · rintro ⟨a,b⟩ (s|x)
    · exact a s
    · change θ x.val = (mark P i (Q (value (rep ok x))) (Q (value (rep ok x)))).eval θ
      rw [key_eval,← rep_eq ok x]
      exact b _

end Live
end JCA.Restricted.Tagged
