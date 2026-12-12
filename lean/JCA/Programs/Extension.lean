import JCA.Programs.Monadic
import JCA.Programs.Scheme

namespace JCA.Programs.Extension
open Pattern Monadic

inductive Var
  | h | k | u | v

def names : Roster Var :=
  ⟨[.h,.k,.u,.v],by intro x; cases x <;> simp,by simp⟩

variable {S H : Type} {r : S → Nat} (a b : Tree r)

def D : Bool → Constraint r Var
  | false => [⟨hole .h,lift a⟩,⟨hole .k,lift b⟩]
  | true => [⟨hole .u,hole .v⟩]

def C : Bool → Constraint r Var
  | false => []
  | true => [⟨hole .h,lift b⟩,⟨hole .k,lift a⟩]

@[simp] theorem d₀ (g : Var → Tree r) :
    Holds (D a b false) g ↔ g .h = a ∧ g .k = b := by simp [D,Holds,eval]

@[simp] theorem d₁ (g : Var → Tree r) : Holds (D a b true) g ↔ g .u = g .v := by
  simp [D,Holds,eval]

@[simp] theorem c₁ (g : Var → Tree r) : Holds (C a b true) g ↔ g .h = b ∧ g .k = a := by
  simp [C,Holds,eval]

theorem feasible : Feasible (D a b) (C a b) := by
  rintro (_|_)
  · exact ⟨fun x => match x with | .h => a | _ => b,(d₀ _ _ _).mpr ⟨rfl,rfl⟩,
      fun _ mem => by cases mem⟩
  · exact ⟨fun x => match x with | .k => a | _ => b,(d₁ _ _ _).mpr rfl,
      (c₁ _ _ _).mpr ⟨rfl,rfl⟩⟩

theorem obstructed (unary : ∀ s, r s ≤ 1) (za : Null a) (zb : Null b) (ne : a ≠ b) :
    ¬ HasAnswer (D a b) (C a b) := by
  rw [answers_are_patterns false names.complete]
  rintro ⟨H,Q,h⟩
  obtain ⟨g,⟨ρ,e⟩,pre⟩ := (h false).1
  obtain ⟨w,⟨θ,f⟩,matchEq⟩ := (h true).1
  have post := (h true).2 w ⟨θ,f⟩ matchEq
  obtain ⟨ga,gb⟩ := (d₀ _ _ _).mp pre
  obtain ⟨wb,wa⟩ := (c₁ _ _ _).mp post
  have hb := (f .h).symm.trans wb
  have ka := (f .k).symm.trans wa
  obtain ⟨x,hx⟩ := changes za ne ((e .h).symm.trans ga) hb
  obtain ⟨y,hy⟩ := changes zb (Ne.symm ne) ((e .k).symm.trans gb) ka
  rw [hx,eval] at hb
  rw [hy,eval] at ka
  have eq := (f .u).symm.trans (((d₁ _ _ _).mp matchEq).trans (f .v))
  apply no_pair unary eq (x := x) (y := y) (by rwa [hb]) (by rwa [ka])
    (by rw [hb,ka]; exact Ne.symm ne)
  intro σ same
  obtain ⟨e1,e2⟩ := (c₁ a b (fun z => (Q z).eval σ)).mp
    ((h true).2 _ ⟨σ,fun _ => rfl⟩ ((d₁ _ _ _).mpr same))
  simp only [hx,hy,eval] at e1 e2
  exact ⟨e1.trans hb.symm,e2.trans ka.symm⟩

open Branching

theorem closed_eval {T X : Type} {k : T → Nat} (F : Frames r k) (s : Tree r)
    (θ : X → Tree k) : (F.term (lift s)).eval θ = F.tree s := by
  let p : Pattern r X := lift s
  have h := F.eval_term p (fun _ => s)
  rw [show p.eval _ = s from eval_lift _ _] at h
  exact (congr_eval _ fun x occ => (no_lift _ x (F.occurs_of_term occ)).elim).trans h

variable (P : Program r Var)

def arr (l r : P.Term H) : P.Term H := Core.function P l r

/-- The arrow lets the equality u = v constrain the two indices
    independently. The new pattern is T(h,k,h → k,B → A). -/
def scheme : Var → P.Term Bool
  | .h => hole false
  | .k => hole true
  | .u => arr P (hole false) (hole true)
  | .v => arr P (lift (P.extend.tree b)) (lift (P.extend.tree a))

theorem arrow_inj {x y u v : P.Ty} :
    P.arrow x y = P.arrow u v ↔ x = u ∧ y = v := by
  constructor
  · intro h
    have e := eq_of_heq (Tree.node.inj h).2
    exact ⟨congrFun e ⟨0,by simp [Program.rank]⟩,congrFun e ⟨1,by simp [Program.rank]⟩⟩
  · rintro ⟨rfl,rfl⟩; rfl

theorem added :
    Answers (P.embed (D a b)) (P.embed (C a b)) (inst (scheme a b P)) := by
  intro i
  constructor
  · let θ := fun z : Bool => if z = i then P.extend.tree a else P.extend.tree b
    refine ⟨fun x => (scheme a b P x).eval θ,⟨θ,fun _ => rfl⟩,?_⟩
    cases i <;> simp [Program.embed,D,Holds,Frames.translate,Frames.eqn,closed_eval,
      scheme,arr,Core.eval_function,θ,show ∀ x : Var, P.extend.term (hole x) = hole x from
        fun _ => rfl,eval]
  · rintro g ⟨θ,eq⟩ pre
    rw [funext eq] at pre ⊢
    cases i with
    | false => intro _ mem; cases mem
    | true =>
      have var : ∀ x : Var, P.extend.term (hole x) = hole x := fun _ => rfl
      simp [Program.embed,D,Holds,Frames.translate,Frames.eqn,scheme,arr,Core.eval_function,
        var,eval,arrow_inj] at pre
      simpa [Program.embed,C,Holds,Frames.translate,Frames.eqn,closed_eval,scheme,
        var,eval] using pre

theorem new_type (A : Compiles P (D a b) (C a b)) (syms : Roster S)
    (Γ : InvarGenT.Env) (inv : InvarGenT.Invariant) :
    Core.LiveType P syms Γ inv (P.tag (scheme a b P)) P.result :=
  (Core.fixed_result syms A Γ inv _).mpr (added a b P)

theorem distinction (unary : ∀ s, r s ≤ 1) (za : Null a) (zb : Null b) (ne : a ≠ b) :
    ¬ HasAnswer (D a b) (C a b) ∧ (prepare names (feasible a b)).program.Typable := by
  let A := prepare names (feasible a b)
  exact ⟨obstructed a b unary za zb ne,_,_,A.compiles.accepted _ (added a b _)⟩

end JCA.Programs.Extension
