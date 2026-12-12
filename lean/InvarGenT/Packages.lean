import InvarGenT.Reduction

/- The thesis uses the letter χ twice in Table 3.13. The constructor
   declaration has a binary predicate on payload and parameter. The
   ExAbs proof in Appendix A gives a fresh unary predicate the solution
   α = τ'. These predicates play different roles. -/
namespace InvarGenT.Package
open Formula Context

structure Decl where
  tag : Nat
  post : Ty → Ty → Prop

def Decl.ty (d : Decl) (a : Ty) := Ty.data d.tag [a] []

def Decl.ctor (d : Decl) : Ctor where
  arity := 1
  Public := Ty
  Hidden := Ty
  result := d.ty
  datatype a := ⟨d.tag, [a], [], rfl⟩
  guard a payload := d.post payload a
  field _ payload _ := payload

def Decl.pack (d : Decl) (e : Expr) := Expr.ctor d.ctor (fun _ => e)
def Decl.openAs (d : Decl) (x : Name) := Pat.ctor d.ctor (fun _ => .bind x)

variable {inv : Invariant} {c : Bool} {Γ : Env} {d : Decl} {e : Expr} {a t : Ty} {x : Name}

@[simp] theorem ty_inj {a b} : d.ty a = d.ty b ↔ a = b := by simp [Decl.ty]

/-- Every ordinary return actually constructs the package, so its branch
    must establish the postcondition for the payload it produces. -/
theorem pack_iff :
    (gen inv c Γ (d.pack e) (d.ty a)).Holds ↔
    ∃ payload, d.post payload a ∧ (gen inv false Γ e payload).Holds := by
  simp only [Decl.pack, gen, Holds, Decl.ctor, ty_inj, holds_each]
  constructor
  · rintro ⟨b, payload, rfl, post, fields⟩
    exact ⟨payload, post, fields 0⟩
  · rintro ⟨payload, post, h⟩
    exact ⟨a, payload, rfl, post, fun _ => h⟩

theorem open_binds {Δ : Bindings} :
    (d.openAs x).Binds (d.ty a) Δ ↔ ∃ payload, d.post payload a ∧ Δ = [(x,payload)] := by
  rw [← Pat.up_iff]
  simp only [Decl.openAs, Pat.up, Decl.ctor, ty_inj]
  constructor
  · rintro ⟨_, payload, fields, rfl, post, rfl, values⟩
    refine ⟨payload, post, ?_⟩
    simp [gather, values]
  · rintro ⟨payload, post, rfl⟩
    exact ⟨a, payload, fun _ => [(x,payload)], rfl, post, rfl, fun _ => rfl⟩

/-- The result type is chosen outside the quantifier over payload types. -/
theorem opening_iff :
    Clause inv false c Γ (d.openAs x) Fin.elim0 Fin.elim0 e (d.ty a) t ↔
    ∀ payload, d.post payload a → Typed inv c (Γ.extend [(x,payload)]) e t := by
  constructor
  · intro arm payload post
    cases arm with
    | arm _ h =>
      cases h _ (open_binds.mpr ⟨payload,post,rfl⟩) (by simp [Facts]) with
      | guards _ _ _ _ body => exact body fun j => Fin.elim0 j
  · intro h
    refine .arm (.inr (.ctor (k := d.ctor) a (fun _ _ _ => .bind _ _))) ?_
    intro Δ bind _
    obtain ⟨payload, post, rfl⟩ := open_binds.mp bind
    exact .guards Fin.elim0 Fin.elim0 (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
      fun _ => h payload post

def result : Ty → Ty
  | .arr _ t => result t
  | t => t

/-- The final codomain of a normalized, marked abstraction must have the
    nominated package tag. Its arms have already been wrapped. -/
def marked (d : Decl) (inv : Invariant) (c : Bool) (Γ : Env) (fn : Expr) (t : Ty) :=
  Formula.ex fun a => .both (.atom (result t = d.ty a)) (gen inv c Γ fn t)

/-- Keep the extra return parameter predicate separate from d.post. -/
def withAux (d : Decl) (aux : Ty → Prop) (inv : Invariant)
    (c : Bool) (Γ : Env) (fn : Expr) (t : Ty) :=
  Formula.ex fun ret => .both (.atom (result t = ret))
    (.both (.ex fun a => .both (.atom (ret = d.ty a)) (.atom (aux a))) (gen inv c Γ fn t))

theorem auxiliary_iff {fn : Expr} {aux : Ty → Prop} :
    (withAux d aux inv c Γ fn t).Holds ↔
    (marked d inv c Γ fn t).Holds ∧ ∀ b, result t = d.ty b → aux b := by
  constructor
  · rintro ⟨ret, eq, ⟨a, same, ok⟩, body⟩
    have tag := Eq.trans eq same
    refine ⟨⟨a, tag, body⟩, fun b hb => ?_⟩
    exact (ty_inj.mp (tag.symm.trans hb)) ▸ ok
  · rintro ⟨⟨a, eq, body⟩, h⟩
    exact ⟨result t, rfl, ⟨a, eq, h a eq⟩, body⟩

/-- A witness for the public parameter as in the ExAbs premise.
    It can mention only variables from W. -/
def ExAbs {W : Type} (d : Decl) (inv : Invariant) (c : Bool)
    (Γ : Context.Context W) (fn : Expr) (t index : Family W) :=
  Derives inv c Γ fn t ∧ ∀ w, result (t w) = d.ty (index w)

theorem exAbs_iff {W : Type} {env : Context.Context W} {fn} {τ index : Family W} :
    ExAbs d inv c env fn τ index ↔
    ∀ w, (withAux d (fun a => a = index w) inv c (env w) fn (τ w)).Holds := by
  constructor
  · rintro ⟨deriv, shape⟩ w
    exact ⟨_, rfl, ⟨index w, shape w, rfl⟩, reduction.mp deriv w⟩
  · intro h
    simp only [withAux, Holds] at h
    constructor
    · exact reduction.mpr fun w => by obtain ⟨_,_,_,body⟩ := h w; exact body
    · intro w
      obtain ⟨_,rfl,⟨_,eq,rfl⟩,_⟩ := h w
      exact eq

theorem marked_iff {W : Type} {env : Context.Context W} {fn} {τ : Family W} :
    (∀ w, (marked d inv c (env w) fn (τ w)).Holds) ↔
      ∃ index, ExAbs d inv c env fn τ index := by
  constructor
  · intro h
    simp only [marked, Holds] at h
    exact ⟨fun w => (h w).choose,
      reduction.mpr fun w => (h w).choose_spec.2, fun w => (h w).choose_spec.1⟩
  · rintro ⟨index, deriv, shape⟩ w
    exact ⟨index w, shape w, reduction.mp deriv w⟩

end InvarGenT.Package

namespace InvarGenT.Package.Examples
open Formula

def any : Decl := ⟨3, fun _ _ => True⟩

/-- An attempted escape asks the caller to return the opened payload
    at some fixed type. Opening it at two different types refutes that. -/
theorem no_escape (Γ : Env) (inv : Invariant) (a : Ty) :
    ¬ ∃ t, Clause inv false false Γ (any.openAs 0) Fin.elim0 Fin.elim0 (.var 0) (any.ty a) t := by
  rintro ⟨t,h⟩
  have eq (u : Ty) : t = u := by
    cases opening_iff.mp h u trivial with
    | var inst => exact inst
  cases (eq .bool).symm.trans (eq (.int 0))

/-- One declaration with an inhabited fiber and an empty fiber. -/
def restricted : Decl := ⟨4, fun payload a => payload = .int 0 ∧ a = .bool⟩

theorem live_pack (inv : Invariant) (Γ : Env) (n : Int) (a : Ty) :
    (gen inv false Γ (restricted.pack (.lit n)) (restricted.ty a)).Holds ↔
      n = 0 ∧ a = .bool := by
  rw [pack_iff]
  simp [restricted, gen, and_comm]

-- The only guard is 1 ≤ 0. No call constructs a result.
def dead : Expr :=
  .abs (n := 1) (fun _ => .wild) (fun _ => 1)
    (fun _ _ => .lit 1) (fun _ _ => .lit 0) (fun _ => .reject)

theorem projection_is_stronger (inv : Invariant) (Γ : Env) :
    let t := Ty.arr .bool (restricted.ty (.int 1))
    (marked restricted inv true Γ dead t).Holds ∧
      ¬ (withAux restricted (fun a => ∃ u, restricted.post u a) inv true Γ dead t).Holds := by
  intro t
  constructor
  · refine ⟨.int 1, rfl, (gen_iff ..).mpr (.abs ?_)⟩
    intro i
    refine .arm (.inr (.wild _)) fun _ _ _ =>
      .guards (fun _ => 1) (fun _ => 0) (fun _ => .lit 1) (fun _ => .lit 0) ?_
    intro le
    have : (1 : Int) ≤ 0 := le 0
    omega
  · intro h
    obtain ⟨_, _, bad⟩ := (auxiliary_iff.mp h).2 (.int 1) rfl
    cases bad

end InvarGenT.Package.Examples
