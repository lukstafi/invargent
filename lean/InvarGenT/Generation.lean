import InvarGenT.Typing

namespace InvarGenT
open Formula

/-- Only an explicit negative arm skips the downward check. -/
def fitGoal (p : Pat) (s : Ty) : Expr → Formula
  | .reject => .atom True
  | _ => p.down s

@[simp] theorem fitGoal_iff (p : Pat) (s : Ty) (e : Expr) :
    (fitGoal p s e).Holds ↔ e = .reject ∨ p.Fits s := by
  cases e <;> simp [fitGoal]

/-- Generate a clause from the generators for its subexpressions.
    The guard indices are chosen under the bindings and before testing
    the comparisons. The answer type t has already been fixed. -/
def clauseGoal (inv : Invariant) (receives : Bool) (Γ : Env) (p : Pat)
    {m : Nat} (l r : Fin m → Env → Ty → Formula) (e : Expr)
    (body : Env → Ty → Formula) (s t : Ty) : Formula :=
  .both (fitGoal p s e)
    (.all fun Δ => .imp (p.up s Δ ∧ Facts inv receives s Δ)
      (.ex fun a : Fin m → Int => .ex fun b : Fin m → Int =>
        .both (.each fun j => l j (Γ.extend Δ) (.int (a j)))
          (.both (.each fun j => r j (Γ.extend Δ) (.int (b j)))
            (.imp (∀ j, a j ≤ b j) (body (Γ.extend Δ) t)))))

def gen (inv : Invariant) (chain : Bool) (Γ : Env) : Expr → Ty → Formula
  | .var x, t => .ex fun u => .both (.atom (Γ x u)) (.atom (u = t))
  | .lit n, t => .atom (.int n = t)
  | .add a b, t => .ex fun m => .ex fun n =>
    .both (gen inv false Γ a (.int m)) (.both (gen inv false Γ b (.int n))
      (.atom (.int (m+n) = t)))
  | .scale k a, t => .ex fun n =>
    .both (gen inv false Γ a (.int n)) (.atom (.int (k*n) = t))
  | .ctor k args, t => .ex fun a => .ex fun b =>
    .both (.atom (k.result a = t)) (.both (.atom (k.guard a b))
      (.each fun i => gen inv false Γ (args i) (k.field a b i)))
  | .app f x, t => .ex fun u =>
    .both (gen inv false Γ f (.arr u t)) (gen inv false Γ x u)
  | .abs p _ l r e, t => .ex fun a => .ex fun b =>
    .both (.atom (.arr a b = t)) (.each fun i =>
      clauseGoal inv chain Γ (p i)
        (fun j Δ => gen inv false Δ (l i j))
        (fun j Δ => gen inv false Δ (r i j))
        (e i) (fun Δ => gen inv chain Δ (e i)) a b)
  | .reject, _ => .atom False
  | .assertLe a b e, t => .ex fun m => .ex fun n =>
    .both (.atom (m ≤ n)) (.both (gen inv false Γ a (.int m))
      (.both (gen inv false Γ b (.int n)) (gen inv false Γ e t)))
  | .assertEq a b e, t => .ex fun u => .ex fun v =>
    .both (.atom (u = v)) (.both (gen inv false Γ a u)
      (.both (gen inv false Γ b v) (gen inv false Γ e t)))
  | .letIn p rhs e, t => .ex fun a =>
    .both (gen inv false Γ rhs a)
      (clauseGoal inv false Γ p Fin.elim0 Fin.elim0 e (fun Δ => gen inv chain Δ e) a t)
  | .letRec x σ rhs e, t =>
    .both (.atom (Expr.RecValue (some x) rhs))
      (.both (.all fun u => .imp (σ u) (gen inv true (Γ.push x σ) rhs u))
        (.both (.ex fun u => .atom (σ u)) (gen inv chain (Γ.push x σ) e t)))

theorem clauseGoal_iff {inv : Invariant} {receives chain : Bool} {Γ : Env} {p : Pat}
    {m : Nat} {l r : Fin m → Expr} {e : Expr} {s t : Ty}
    {left right : Fin m → Env → Ty → Formula} {body : Env → Ty → Formula}
    (hl : ∀ j Δ u, (left j Δ u).Holds ↔ Typed inv false Δ (l j) u)
    (hr : ∀ j Δ u, (right j Δ u).Holds ↔ Typed inv false Δ (r j) u)
    (hb : ∀ Δ u, (body Δ u).Holds ↔ Typed inv chain Δ e u) :
    (clauseGoal inv receives Γ p left right e body s t).Holds ↔
      Clause inv receives chain Γ p l r e s t := by
  simp only [clauseGoal, Holds, fitGoal_iff, Pat.up_iff, holds_each, hl, hr, hb]
  constructor
  · rintro ⟨fit, h⟩
    refine .intro fit fun Δ bind facts => ?_
    obtain ⟨a, b, lhs, rhs, rest⟩ := h Δ ⟨bind, facts⟩
    exact .intro a b lhs rhs rest
  · rintro ⟨fit, h⟩
    refine ⟨fit, fun Δ ⟨bind, facts⟩ => ?_⟩
    cases h Δ bind facts with
    | intro a b lhs rhs rest => exact ⟨a, b, lhs, rhs, rest⟩

/-- Pointwise constraint derivation for fixed annotations. In particular,
    completeness here makes no claim about discovering the annotations. -/
theorem gen_iff (inv : Invariant) (chain : Bool) (Γ : Env) (e : Expr) (t : Ty) :
    (gen inv chain Γ e t).Holds ↔ Typed inv chain Γ e t := by
  induction e generalizing chain Γ t with
  | var x =>
    simp only [gen, Holds, exists_eq_right]
    exact ⟨fun h => .var h, fun h => by cases h; assumption⟩
  | lit n =>
    simp only [gen, Holds]
    constructor
    · rintro rfl
      exact .lit _
    · intro h; cases h; rfl
  | add a b ia ib =>
    simp only [gen, Holds, ia, ib]
    constructor
    · rintro ⟨m,n,ha,hb,rfl⟩
      exact .add ha hb
    · intro h; cases h with
      | add ha hb => exact ⟨_, _, ha, hb, rfl⟩
  | scale k a ia =>
    simp only [gen, Holds, ia]
    constructor
    · rintro ⟨n,ha,rfl⟩
      exact .scale _ ha
    · intro h; cases h with
      | scale _ ha => exact ⟨_, ha, rfl⟩
  | ctor k args ih =>
    simp only [gen, Holds, holds_each, ih]
    constructor
    · rintro ⟨a,b,rfl,guard,hs⟩
      exact .ctor a b guard hs
    · intro h; cases h with
      | ctor a b guard hs => exact ⟨a,b,rfl,guard,hs⟩
  | app f x fi xi =>
    simp only [gen, Holds, fi, xi]
    constructor
    · rintro ⟨u,hf,hx⟩
      exact .app hf hx
    · intro h; cases h with
      | app hf hx => exact ⟨_,hf,hx⟩
  | abs p m l r e il ir ie =>
    simp only [gen, Holds, holds_each]
    constructor
    · rintro ⟨a,b,rfl,h⟩
      exact .abs fun i => (clauseGoal_iff (il i · false) (ir i · false) (ie i chain)).mp (h i)
    · intro h; cases h with
      | abs h => exact ⟨_,_,rfl,fun i =>
          (clauseGoal_iff (il i · false) (ir i · false) (ie i chain)).mpr (h i)⟩
  | reject =>
    constructor <;> intro h <;> cases h
  | assertLe a b e ia ib ie =>
    simp only [gen, Holds, ia, ib, ie]
    constructor
    · rintro ⟨m,n,le,ha,hb,he⟩
      exact .assertLe ha hb le he
    · intro h; cases h with
      | assertLe ha hb le he => exact ⟨_,_,le,ha,hb,he⟩
  | assertEq a b e ia ib ie =>
    simp only [gen, Holds, ia, ib, ie]
    constructor
    · rintro ⟨u,v,rfl,ha,hb,he⟩
      exact .assertEq ha hb he
    · intro h; cases h with
      | assertEq ha hb he => exact ⟨_,_,rfl,ha,hb,he⟩
  | letIn p rhs e ir ie =>
    simp only [gen, Holds, ir]
    have eq (a : Ty) :=
      clauseGoal_iff (inv := inv) (receives := false) (Γ := Γ) (p := p)
        (s := a) (t := t) (l := Fin.elim0) (r := Fin.elim0)
        (left := Fin.elim0) (right := Fin.elim0)
        (fun j => Fin.elim0 j) (fun j => Fin.elim0 j) (ie chain)
    constructor
    · rintro ⟨a,h,rest⟩
      exact .letIn h ((eq a).mp rest)
    · intro h; cases h with
      | letIn h rest => exact ⟨_,h,(eq _).mpr rest⟩
  | letRec x σ rhs e ir ie =>
    simp only [gen, Holds, ir, ie]
    constructor
    · rintro ⟨safe,defn,nonempty,body⟩
      exact .letRec safe defn nonempty body
    · intro h; cases h with
      | letRec safe defn nonempty body => exact ⟨safe,defn,nonempty,body⟩

theorem checked_expression {check : Prop → Formula → Prop} (trust : Reliable check)
    {inv chain Γ e t} (ok : Accepted check (gen inv chain Γ e t)) :
    Typed inv chain Γ e t :=
  (gen_iff ..).mp (accepted_holds trust ok)

end InvarGenT
