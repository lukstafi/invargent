import InvarGenT.Indexed.Clause
import InvarGenT.Indexed.Key

namespace InvarGenT.Indexed
open Symbolic SortModel

/-- Applications and let bindings carry the intermediate type. Hide
    binds integer names in these annotations only. -/
inductive Code where
  | var (x : Name) (args : Instance)
  | number (v : Number)
  | construct (d : Decl) (args : Instance) (fields : Fin d.arity → Code)
  | app (dom : TypeExpr) (f x : Code)
  | abs {n : Nat} (arms : Fin n → Arm) (count : Fin n → Nat)
      (guards : (i : Fin n) → Fin (count i) → Guard) (body : Fin n → Code)
  | assertLe (l r : Number) (body : Code)
  | assertEq (t : TypeExpr) (l r body : Code)
  | reject
  | letIn (x : Name) (u : TypeExpr) (rhs body : Code)
  | openAt (a : Arm) (u : TypeExpr) (rhs body : Code)
  | supply (x : Name) (key : Key) (body : Code)
  | hide (xs : List Name) (body : Code)

namespace Code

def erase : Code → Expr
  | .var x _ => .var x
  | .number v => v.erase
  | .construct d _ args => .ctor d.ctor fun i => (args i).erase
  | .app _ f x => .app f.erase x.erase
  | .abs arms count guards body =>
    .abs (fun i => (arms i).erase) count (fun i j => (guards i j).left.erase)
      (fun i j => (guards i j).right.erase) (fun i => (body i).erase)
  | .reject => .reject
  | .assertLe l r e => .assertLe l.erase r.erase e.erase
  | .assertEq _ a b e => .assertEq a.erase b.erase e.erase
  | .letIn x _ rhs body => .letIn (.bind x) rhs.erase body.erase
  | .openAt a _ rhs body => .letIn a.erase rhs.erase body.erase
  | .supply _ _ e => e.erase
  | .hide _ e => e.erase

def negative : Code → Bool
  | .reject => true
  | _ => false

theorem rejected {e : Code} (yes : e.negative) : e.erase = .reject := by
  cases e <;> simp_all [negative,erase]

def gen (labels : List Nat) (G : Globals) (c : Bool) (Γ : Locals) : Code → TypeExpr → F
  | .var x args,t => reference G Γ x args t
  | .number v,t => .and (v.check G Γ) ((TypeExpr.int v.index).equal t)
  | .construct d args fields,t =>
    .and ((TypeExpr.data d.tag (rename args d.result)).equal t)
      (.and (tests (d.guard.map (changeTest args)))
        (each fun i => gen labels G false Γ (fields i) ((d.field i).apply args)))
  | .app u f x,t => .and (gen labels G false Γ f (.arr u t)) (gen labels G false Γ x u)
  | .abs arms _ guards body,.arr s t =>
    each fun i => clause labels c G Γ (arms i) (guards i) (body i).negative s t
      (fun Γ' => gen labels G c Γ' (body i) t)
  | .abs ..,_ | .reject,_ => impossible
  | .assertLe l r e,t =>
    .and (l.check G Γ) (.and (r.check G Γ)
      (.and (le l.index r.index) (gen labels G false Γ e t)))
  | .assertEq u l r e,t =>
    .and (gen labels G false Γ l u) (.and (gen labels G false Γ r u) (gen labels G false Γ e t))
  | .letIn x u rhs body,t =>
    .and (gen labels G false Γ rhs u) (gen labels G c ((x,u)::Γ) body t)
  | .openAt a u rhs body,t =>
    .and (gen labels G false Γ rhs u) (clause labels false G Γ a (k := 0) Fin.elim0
      body.negative u t (fun Γ' => gen labels G c Γ' body t))
  | .supply x k e,t => k.choose x Γ t (gen labels G c Γ e t)
  | .hide xs e,t =>
    if clear xs Γ t then .ex xs (gen labels G c Γ e t) else impossible

end Code
end InvarGenT.Indexed

namespace InvarGenT.Indexed.Code
variable {labels : List Nat} {G : Globals} {c : Bool} {Γ : Locals}
    {ρ : Val} {e : Code} {t : TypeExpr}

theorem generated (ok : valid ρ (gen labels G c Γ e t)) :
    Typed (invariant labels) c (env G ρ Γ) e.erase (t.eval ρ) := by
  induction e generalizing c Γ t ρ with
  | var x args => exact .var (reference_ok (args := args) ok)
  | number v =>
    rw [← ((TypeExpr.int v.index).equal_iff t ρ).mp ok.2]
    exact Number.typed _ c ok.1
  | construct d args fields ih =>
    have result := ((TypeExpr.data d.tag (rename args d.result)).equal_iff t ρ).mp ok.1
    rw [TypeExpr.eval,rename_val] at result
    rw [← result]
    refine Judgment.ctor (k := d.ctor) (val (point ρ args) d.result) (point ρ args)
      ⟨rfl,(change_all ..).mp ((tests_iff ..).mp ok.2.1)⟩ ?_
    intro i
    have field := ih i (c := false) (t := (d.field i).apply args) (ρ := ρ) (Γ := Γ)
      ((each_iff _ ρ).mp ok.2.2 i)
    rw [TypeExpr.apply_eval] at field
    exact field
  | app u f x ih jh =>
    exact .app (ih (c := false) (t := .arr u t) ok.1) (jh (c := false) (t := u) ok.2)
  | abs arms count guards body ih =>
    cases t with
    | arr s t =>
      rw [erase,TypeExpr.eval]
      apply Judgment.abs
      intro i
      rw [gen] at ok
      exact clause_ok ((each_iff _ ρ).mp ok i) (rejected (e := body i))
        (fun Γ' τ h => ih i (Γ := Γ') (ρ := τ) h)
    | _ => exact (absurdity _ ok).elim
  | reject => exact (absurdity _ ok).elim
  | assertLe l r body ih =>
    exact .assertLe (Number.typed (v := l) _ false ok.1)
      (Number.typed (v := r) _ false ok.2.1) ok.2.2.1 (ih ok.2.2.2)
  | assertEq u l r body ih jh kh =>
    exact .assertEq (ih (t := u) (c := false) ok.1) (jh (t := u) (c := false) ok.2.1)
      (kh ok.2.2)
  | letIn x u rhs body ih jh =>
    refine .letIn (ih (c := false) (t := u) ok.1) (.arm (.inr (.bind ..)) ?_)
    intro Δ bind _
    cases bind
    refine .guards Fin.elim0 Fin.elim0 (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) (fun _ => ?_)
    have h := jh (Γ := (x,u)::Γ) ok.2
    rw [show (x,u)::Γ = [(x,u)] ++ Γ from rfl,extend_ground] at h
    exact h
  | openAt a u rhs body ih jh =>
    refine .letIn (ih (t := u) (c := false) ok.1) ?_
    rw [gen] at ok
    have test := clause_ok (c := c) (ρ := ρ) ok.2 (rejected (e := body))
      (fun Γ' τ h => jh (Γ := Γ') (ρ := τ) h)
    have empty (f : Fin 0 → Expr) : f = Fin.elim0 := funext fun i => Fin.elim0 i
    rw [empty (fun i => ((Fin.elim0 i : Guard).left.erase)),
      empty (fun i => ((Fin.elim0 i : Guard).right.erase))] at test
    exact test
  | supply x k e ih =>
    rw [gen] at ok
    obtain ⟨fresh,h⟩ := k.chooses ok
    have next := ih (ρ := update [x] ρ (fun _ => k.value ρ)) (Γ := Γ) (t := t) (c := c) h
    obtain ⟨envEq,tEq⟩ := independent fresh G ρ (fun _ => k.value ρ)
    rw [envEq,tEq] at next
    exact next
  | hide xs e ih =>
    rw [gen] at ok
    split at ok
    · rename_i clear
      obtain ⟨τ,h⟩ := ok
      have next := ih (ρ := update xs ρ τ) (Γ := Γ) (t := t) (c := c) h
      obtain ⟨envEq,tEq⟩ := independent clear G ρ τ
      rw [envEq,tEq] at next
      exact next
    · exact (absurdity _ ok).elim

end InvarGenT.Indexed.Code
