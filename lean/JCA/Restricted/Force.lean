import JCA.Restricted.Names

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

theorem tested (i : Bool) (θ : Param H I t → (P).Ty) (v : Grid.V t) :
    (P).useIndices i θ (.inr (v,true)) =
      key P i v (((F).term (Grid.shape v)).eval (fun w => θ (.inr w))) := by
  change key P i v (((P).extend.term ((old t).term ((Grid.shape v).sub
    (fun w => hole (Sum.inr (α := H ⊕ I) w))))).eval θ) = _
  rw [old_eq,← Frames.sub_term,eval_sub]; rfl


variable {Q : Public R t → (program E A t).Term X} (ok : Accept (program E A t) Q)
namespace Live

include ok

theorem old_distinct (s : R.Slot) (v : Grid.V t) (i : Bool)
    {θ : X → (P).Ty} (pre : Pre E A t i (fun v => (Q v).eval θ)) (u : (P).Ty) :
    θ ((before ok).name s) ≠ key P i v u := by
  by_cases same : R.group s.owner = i
  · subst i
    rw [checked ok s θ pre]
    intro e
    cases (Tree.node.inj e).1
  · obtain ⟨a,b,e⟩ := (B).other_rhs E.plan i s same
    have h := (unpack_premise E F (B).pad_keeps _ _).mp pre.1 s
    change ((prev E A t Q) (.inr s)).eval θ = _ at h
    rw [(before ok).slot,eval,e] at h
    rw [h]
    intro bad
    cases (Tree.node.inj bad).1

/-- Replay one case with no tags on the parameters outside the slot
    list. Then each tag in that case identifies its unique parameter. -/
theorem replay (i : Bool) :
    ∃ θ, Pre E A t i (fun v => (Q v).eval θ) ∧
      ∀ x v u, θ x = key P i v u → x = name ok v := by
  obtain ⟨ω,h⟩ := witness ok i
  let d := defs ok i
  have sat : d.Solves ω := (equation ok i ω).mpr h
  let init : X → (P).Ty := fun _ => (B).alphabet.base
  let θ := fun x => d.run init (d.depth ω x + 1) x
  have solved : d.Solves θ := by
    intro s
    unfold θ
    rw [Definitions.run,d.rule_name]
    apply congr_eval
    intro x occ
    exact d.stable sat init _ x (d.lower sat occ) _ (Nat.lt_succ_self _)
  have pre := (equation ok i θ).mp solved
  refine ⟨θ,pre,?_⟩
  intro x v u e
  cases r : d.rule x with
  | none =>
    unfold θ at e
    rw [Definitions.run,r] at e
    cases (Tree.node.inj e).1
  | some s =>
    rw [← d.name_rule r] at e ⊢
    cases s with
    | inl s => exact (old_distinct ok s v i pre u e).elim
    | inr w =>
      have q : key P i w ((Q (value w)).eval θ) = key P i v u :=
        (solved (.inr w)).symm.trans e
      rw [(key_inj P q).1]
      rfl

theorem tag_at (i : Bool) (v : Grid.V t)
    {θ : X → (P).Ty} (pre : Pre E A t i (fun v => (Q v).eval θ)) :
    ∃ u, (Q (test v)).eval θ = key P i v u := by
  obtain ⟨c,h⟩ := ((translated _ _ _ Q).mp ok i).2 θ pre
  exact ⟨_,(h (.inr (v,true))).trans (tested i c v)⟩

/-- The tag demanded on the field and the tag supplied by K must
    come from the same bare parameter in the answer. -/
theorem tied (v : Grid.V t) : Q (test v) = Q (slot v) := by
  obtain ⟨θ,h,only⟩ := replay ok false
  obtain ⟨ρ,k⟩ := witness ok true
  obtain ⟨u,a⟩ := tag_at ok false v h
  obtain ⟨w,b⟩ := tag_at ok true v k
  cases e : Q (test v) with
  | hole x =>
    rw [e,eval] at a
    rw [only _ _ _ a,aux ok]
  | node s args =>
    rw [e,eval] at a b
    cases (Tree.node.inj a).1.symm.trans (Tree.node.inj b).1

theorem solved (i : Bool) (θ : X → (P).Ty)
    (pre : Pre E A t i (fun v => (Q v).eval θ)) (c : Param H I t → (P).Ty)
    (tests : ∀ v, (Q (test v)).eval θ = (P).useIndices i c (.inr (v,true)))
    (vals : ∀ v, (Q (value v)).eval θ = c (.inr v)) :
    (fun v => c (.inr v)) = Grid.solution (t := t) F := by
  apply Grid.determined
  intro v
  have h := tests v
  have k : (Q (slot v)).eval θ = key P i v ((Q (value v)).eval θ) := pre.2 v
  rw [tied ok,k,vals,tested] at h
  exact (key_inj P h).2.2

end Live
end JCA.Restricted.Tagged
