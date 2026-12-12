import JCA.Branching.Counterexample
import JCA.Branching.Pack
import JCA.Strategy

namespace JCA.Branching.Counterexample
open Pattern Binary.Signature

variable {S : Type} {r : S → Nat} (P : Padding r)

def D₂ (row : Bool) := packed (D row)
def C₂ (row : Bool) := packed (C row)

theorem ordinary (big : 3 ≤ r P.f) :
    ¬ HasAnswer D₂ C₂ ∧ HasAnswer (P.rows D₂) (P.rows C₂) :=
  ⟨fun h => impossible ((packed_iff D C).mp h),
   (Frames.packed_iff P.pad_keeps D C).mpr (possible P big)⟩

/-- The first row alone suffices under ∀ h₁ h₂ h₃ ∃ x. -/
def U (i : Fin 4) := i < 3
def test : Constraint arity (Fin 4) := [⟨hole 3, lift b⟩]
def force : Constraint arity (Fin 4) :=
  [⟨hole 0,lift atom⟩,⟨hole 1,lift atom⟩,⟨hole 2,lift atom⟩]

theorem pre₁ (g : Fin 4 → T) : Holds test g ↔ g 3 = b := by
  simp [test,Holds,eval]

theorem post₁ (g : Fin 4 → T) :
    Holds force g ↔ g 0 = atom ∧ g 1 = atom ∧ g 2 = atom := by
  simp [force,Holds,eval]

theorem impossible₁ :
    ¬ HasPrefixAnswer U (fun _ : Unit => test) (fun _ => force) := by
  intro h
  obtain ⟨B,scope,answer⟩ := (term_strategy U source test force).mp h
  obtain ⟨⟨g,⟨ω,eq⟩,pre⟩,rel⟩ := (checks_iff source _ _ _).mp answer
  have one := (pre₁ g).mp pre
  rw [eq 3] at one
  have forced (θ : Fin 4 → T) (hit : (B 3).eval θ = b) :
      θ 0 = atom ∧ θ 1 = atom ∧ θ 2 = atom := by
    let q := fun z => (B z).eval θ
    have yes := (post₁ q).mp (rel q ⟨θ,fun _ => rfl⟩ ((pre₁ q).mpr hit))
    unfold q at yes
    rw [scope.1 0 (by unfold U; decide),scope.1 1 (by unfold U; decide),
      scope.1 2 (by unfold U; decide)] at yes
    exact yes
  exact at_most_two (u := 0) (v := 1) (w := 2) (by decide) (by decide) (by decide) one
    (needed one fun θ h => (forced θ h).1) (needed one fun θ h => (forced θ h).2.1)
    (needed one fun θ h => (forced θ h).2.2)

def triple : Pattern r (Fin 4) := .node P.f fun z =>
  if z.val = 0 then .hole 0 else if z.val = 1 then .hole 1 else .hole 2

def body (i : Fin 4) : Pattern r (Fin 4) := if i = 3 then triple P else hole i

theorem fresh : Fresh U (body P) := by
  intro i hi
  unfold U at hi
  refine ⟨i,if_neg (by omega),?_⟩
  intro j lt occ
  rw [body,if_neg (show j ≠ 3 by omega)] at occ
  have : i = j := occ
  omega

theorem gnd (g : Fin 4 → Tree r) (t : T) :
    (P.pad.term (lift t)).eval g = P.pad.tree t := by
  induction t with
  | node s args ih => simp only [lift,Frames.term,eval_sub,Frames.tree,ih]

theorem pre₁_pad (g : Fin 4 → Tree r) : Holds (P.pad.translate test) g ↔ g 3 = P.pad.tree b := by
  simp [Frames.translate,Holds,test,Frames.eqn,gnd,Frames.term,eval]

theorem post₁_pad (g : Fin 4 → Tree r) : Holds (P.pad.translate force) g ↔
    g 0 = P.pad.tree atom ∧ g 1 = P.pad.tree atom ∧ g 2 = P.pad.tree atom := by
  simp [Frames.translate,Holds,force,Frames.eqn,gnd,Frames.term,eval]

theorem possible₁ (big : 3 ≤ r P.f) :
    HasPrefixAnswer U (fun _ : Unit => P.pad.translate test) (fun _ => P.pad.translate force) := by
  apply (prefix_patterns _ P.alphabet _ _).mpr
  refine ⟨Fin 4,body P,fresh P,fun _ => ⟨?_,?_⟩⟩
  · let ω : Fin 4 → Tree r := fun _ => P.pad.tree atom
    refine ⟨_,⟨ω,fun _ => rfl⟩,(pre₁_pad P _).mpr ?_⟩
    change (triple P).eval ω = _
    rw [branch_val,triple,eval]
    congr 1; funext z; split
    · rfl
    · split <;> rfl
  · rintro g ⟨θ,eq⟩ hit
    rw [pre₁_pad,branch_val,eq 3] at hit
    change (triple P).eval θ = _ at hit
    rw [triple,eval] at hit
    have pin := eq_of_heq (Tree.node.inj hit).2
    rw [post₁_pad,funext eq]
    exact ⟨congrFun pin P.first,congrFun pin P.second,congrFun pin ⟨2,big⟩⟩

def D₁ (_ : Unit) := packed test
def C₁ (_ : Unit) := packed force

theorem quantified (big : 3 ≤ r P.f) :
    ¬ HasPrefixAnswer U D₁ C₁ ∧ HasPrefixAnswer U (P.rows D₁) (P.rows C₁) := by
  refine ⟨?_,(Frames.prefix_packed_iff P.pad_keeps U (fun _ => test) (fun _ => force)).mpr
    (possible₁ P big)⟩
  intro h
  have test' := Frames.prefix_packed_iff (id_keeps arity) U (fun _ : Unit => test) (fun _ => force)
  simp only [id_translate] at test'
  exact impossible₁ (test'.mp h)

end JCA.Branching.Counterexample

namespace JCA.Branching.Padding
open Binary.Signature Counterexample

variable {S : Type} {r : S → Nat} (P : Padding r)

/-- Constant padding reflects ordinary answer existence for all instances
    exactly in arity two. Two single-equation rows suffice to see it. -/
theorem ordinary_boundary :
    (∀ D C : Bool → Constraint arity Name,
      (∀ b, (D b).length = 1 ∧ (C b).length = 1) →
      HasAnswer (P.rows D) (P.rows C) → HasAnswer D C) ↔ r P.f = 2 := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro ne
    have pair := ordinary P (by have := P.branch; omega)
    exact pair.1 (h D₂ C₂ (fun _ => ⟨rfl,rfl⟩) pair.2)
  · exact fun eq D C _ => (P.extension eq D C).mp

/-- With a prefix one single-equation row already witnesses the same
    boundary. Three inputs precede one output. -/
theorem prefix_boundary :
    (∀ D C : Unit → Constraint arity (Fin 4),
      (D ()).length = 1 → (C ()).length = 1 →
      HasPrefixAnswer U (P.rows D) (P.rows C) → HasPrefixAnswer U D C) ↔ r P.f = 2 := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro ne
    have pair := quantified P (by have := P.branch; omega)
    exact pair.1 (h D₁ C₁ rfl rfl pair.2)
  · exact fun eq D C _ _ => (P.prefix_extension eq U D C).mp

end JCA.Branching.Padding
