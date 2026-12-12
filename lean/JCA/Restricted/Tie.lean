import JCA.Restricted.Unroll

namespace JCA.Restricted.Separate
open Binary Binary.Problem Binary.Signature Pattern Branching Programs
open Tagged (old key tag key_inj tag_eval old_eq)

variable {G I H X : Type} {L : Layout (G ⊕ I)} {R : Problem L H}
    [DecidableEq H] [DecidableEq I] {E : R.Index}

local notation "P" => program E
local notation "B" => Tagged.pad P
local notation "F" => Padding.pad B
local notation "D" => Padding.rows B E.D
local notation "C" => Padding.rows B E.C
local notation "Vs" => E.variables.sum bits

variable {Q : Public R → (program E).Term X} (ok : Valid E (inst Q))

abbrev prev (E : R.Index) (Q : Public R → (program E).Term X) (v : R.Var) := Q (.inl v)

theorem avoid {q : R.Var → (P).Term X} (sat : (B).Compatible E q) (i : Bool) :
    ∃ θ, Holds (D i) (fun v => (q v).eval θ) ∧ ∀ y u, θ y ≠ key P i u u := by
  let d := sat.rowDefs i
  obtain ⟨ω,h⟩ := sat i
  have solved : d.Solves ω := (sat.solves i ω).mpr h
  let init : X → (P).Ty := fun _ => (B).alphabet.base
  let θ := fun x => d.run init (d.depth ω x + 1) x
  have next : d.Solves θ := by
    intro s
    unfold θ
    rw [Definitions.run,d.rule_name]
    apply congr_eval
    intro x occ
    exact d.stable solved init _ x (d.lower solved occ) _ (Nat.lt_succ_self _)
  refine ⟨θ,(sat.solves i θ).mp next,?_⟩
  intro x u eq
  cases r : d.rule x with
  | none =>
    unfold θ at eq
    rw [Definitions.run,r] at eq
    cases (Tree.node.inj eq).1
  | some s =>
    rw [← d.name_rule r,next] at eq
    change (((F).term (Branching.rhs E.plan i s)).sub q).eval θ = _ at eq
    rw [eval_sub] at eq
    by_cases same : R.group s.owner = i
    · rw [(B).checked_rhs E.plan i s same] at eq
      cases (Tree.node.inj eq).1
    · obtain ⟨_,_,e⟩ := (B).other_rhs E.plan i s same
      rw [e] at eq
      cases (Tree.node.inj eq).1

include ok

theorem compatible : (B).Compatible E (prev E Q) := by
  intro i
  obtain ⟨g,⟨θ,h⟩,pre⟩ := (ok i).1
  rw [funext h] at pre
  exact ⟨θ,pre.1⟩

theorem bare (t : Bool) : ∃ x, Q (.inr t) = hole x := by
  have witness (i : Bool) : ∃ θ u v, (Q (.inr t)).eval θ = key P i u v := by
    obtain ⟨g,h,pre⟩ := (ok i).1
    obtain ⟨u,post⟩ := (ok i).2 g h pre
    obtain ⟨θ,e⟩ := h
    refine ⟨θ,?_⟩
    rw [← e]
    cases t
    · exact ⟨_,_,post⟩
    · exact ⟨_,_,pre.2⟩
  obtain ⟨_,_,_,a⟩ := witness false
  obtain ⟨_,_,_,b⟩ := witness true
  cases e : Q (.inr t) with
  | hole x => exact ⟨x,rfl⟩
  | node s args =>
    rw [e,eval] at a b
    cases (Tree.node.inj a).1.symm.trans (Tree.node.inj b).1

/-- The new slot contains every old column. Its parameter cannot occur
    in any of them, by finiteness of the opening trees. -/
theorem disjoint {x : X} (name : Q (.inr true) = hole x) (v : R.Var) :
    ¬ occurs x (prev E Q v) := by
  obtain ⟨g,⟨θ,h⟩,_,k⟩ := (ok false).1
  have lt := fresh E false (before E g) v
  rw [← k,before,h,h,name,eval] at lt
  exact fun occ => Nat.not_le_of_gt lt (occurs_size occ θ)

theorem replace {x : X} (name : Q (.inr true) = hole x) (i : Bool)
    (θ : X → (P).Ty) (sat : Holds (D i) (fun v => (prev E Q v).eval θ)) :
    ∃ ρ, Pre E i (fun v => (Q v).eval ρ) ∧
      (∀ v, (prev E Q v).eval ρ = (prev E Q v).eval θ) ∧ ∀ y, y ≠ x → ρ y = θ y := by
  classical
  let g v := (prev E Q v).eval θ
  let ρ y := if y = x then marker E i g else θ y
  have same (y : X) (ne : y ≠ x) : ρ y = θ y := if_neg ne
  have eq (v : R.Var) : (prev E Q v).eval ρ = (prev E Q v).eval θ := by
    apply congr_eval
    intro y occ
    apply same
    rintro rfl
    exact disjoint ok name v occ
  refine ⟨ρ,?_,eq,same⟩
  have old : before E (fun v => (Q v).eval ρ) = g := funext eq
  rw [Pre,old,name,eval]
  exact ⟨sat,if_pos rfl⟩

/-- An old match can be replayed without any parameter bound to a tag.
    The only tag available for the diagonal test is then the new slot. -/
theorem tied : Q (.inr false) = Q (.inr true) := by
  obtain ⟨x,h⟩ := bare ok true
  obtain ⟨y,k⟩ := bare ok false
  obtain ⟨θ,sat,free⟩ := avoid (compatible ok) false
  obtain ⟨ρ,pre,_,e⟩ := replace ok h _ _ sat
  obtain ⟨u,test⟩ := (ok false).2 _ ⟨ρ,fun _ => rfl⟩ pre
  rw [k,h]
  by_cases same : y = x
  · rw [same]
  · simp only [k,eval,e _ same] at test
    exact (free y u test).elim

theorem reflect : Answers D C (inst (prev E Q)) := by
  intro i
  constructor
  · obtain ⟨θ,h⟩ := compatible ok i
    exact ⟨_,⟨θ,fun _ => rfl⟩,h⟩
  · rintro g ⟨θ,h⟩ sat
    rw [funext h] at sat ⊢
    obtain ⟨x,name⟩ := bare ok true
    obtain ⟨ρ,pre,eq,_⟩ := replace ok name _ _ sat
    obtain ⟨u,test⟩ := (ok i).2 _ ⟨ρ,fun _ => rfl⟩ pre
    rw [← funext eq,← diagonal]
    exact ⟨u,pre.2.symm.trans (by simpa only [tied ok] using test)⟩

end JCA.Restricted.Separate
