import JCA.Restricted.Test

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


variable {Q : Public R t → (program E A t).Term X} (ok : Accept (program E A t) Q)
namespace Live

include ok

theorem witness (i : Bool) : ∃ θ, Pre E A t i (fun v => (Q v).eval θ) :=
  (((translated E A t Q).mp ok) i).1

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

theorem unique {v w : Grid.V t} (same : name ok v = name ok w) : v = w := by
  obtain ⟨θ,h⟩ := witness ok false
  have e := h.2 v
  have k := h.2 w
  simp only [aux ok,same] at e k
  exact (key_inj P (e.symm.trans k)).1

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

noncomputable def defs (i : Bool) : Definitions (P).rank (R.Slot ⊕ Grid.V t) X where
  name := Sum.elim (before ok).name (name ok)
  unique := by
    rintro (s|v) (q|w) eq
    · exact congrArg _ ((before ok).unique eq)
    · exact (separate ok s w eq).elim
    · exact (separate ok q v eq.symm).elim
    · exact congrArg _ (unique ok eq)
  rhs := Sum.elim ((before ok).rowDefs i).rhs (fun v => mark P i v (Q (value v)))
  depth θ x := (θ x).nodes
  decreases θ sat s x occ := by
    rw [sat]
    cases s with
    | inl s => exact (((B).rooted_rhs E.plan i s).sub (prev E A t Q)).shrinks occ θ
    | inr v =>
      have root : Rooted (mark P i v (Q (value v))) := ⟨_,_,rfl⟩
      exact root.shrinks occ θ

theorem equation (i : Bool) (θ : X → (P).Ty) :
    (defs ok i).Solves θ ↔ Pre E A t i (fun v => (Q v).eval θ) := by
  have old := (before ok).solves i θ
  change _ ↔ Holds (D i) (fun v => ((prev E A t Q) v).eval θ) ∧ _
  rw [← old]
  simp only [aux ok]
  constructor
  · exact fun h => ⟨fun s => h (.inl s),fun v => h (.inr v)⟩
  · rintro ⟨a,b⟩ (s|v)
    · exact a s
    · exact b v

end Live
end JCA.Restricted.Tagged
