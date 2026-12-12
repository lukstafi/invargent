import InvarGenT.Generation

/- Chapter 3. A context W is the type of valuations satisfying the current
   constraints. An environment and a type in context are functions of w : W.
   Hiding extends W with *all* witnesses, and requires that each valuation
   has a lift. Freshness of hidden coordinates is enforced by projection. -/
namespace InvarGenT.Context

abbrev Family (W : Type) := W → Ty
abbrev Context (W : Type) := W → Env

def Extension {W A : Type} (P : W → A → Prop) := {wa : W × A // P wa.1 wa.2}

namespace Extension
variable {W A : Type} {P : W → A → Prop}

def base (z : Extension P) : W := z.val.1
def fresh (z : Extension P) : A := z.val.2
theorem fact (z : Extension P) : P z.base z.fresh := z.property

end Extension

def under {W : Type} (Γ : Context W) (x : Name) (σ : Scheme) : Context W :=
  fun w => (Γ w).push x σ

abbrev GuardIndices (m : Nat) := (Fin m → Int) × (Fin m → Int)

def passes {m : Nat} (g : GuardIndices m) := ∀ j, g.1 j ≤ g.2 j

/-- Context after a successful match. A binding can carry private field
    types, so the result type must still be pulled back from the parent. -/
def MatchWorld {W : Type} (inv : Invariant) (recv : Bool) (p : Pat) (s : Family W) :=
  Extension (fun w Δ => p.Binds (s w) Δ ∧ Facts inv recv (s w) Δ)

variable {W : Type} {inv : Invariant} {recv : Bool} {p : Pat} {s : Family W}

def matched (Γ : Context W) (z : MatchWorld inv recv p s) : Env :=
  (Γ z.base).extend z.fresh

/- All premises of a single rule range over the same valuations. Type
   conversion, hiding and an impossible context are explicit rules.
   Chain and receive flags are those of the ground judgment. -/
mutual
  inductive Derives (inv : Invariant) : {W : Type} → Bool → Context W → Expr → Family W → Prop where
    | hide {W A : Type} {c Γ e} {t : Family W} (P : W → A → Prop) :
        (∀ w, ∃ a, P w a) →
        Derives inv c (fun z : Extension P => Γ z.base) e (fun z => t z.base) →
        Derives inv c Γ e t
    | equ {W : Type} {c Γ e} {s t : Family W} :
        (∀ w, s w = t w) → Derives inv c Γ e s → Derives inv c Γ e t
    | absurd {W : Type} {c Γ e} {t : Family W} :
        (∀ _ : W, False) → Derives inv c Γ e t
    | var {W : Type} {c} {Γ : Context W} {x t} :
        (∀ w, Γ w x (t w)) → Derives inv c Γ (.var x) t
    | lit {W : Type} {c} {Γ : Context W} (n) :
        Derives inv c Γ (.lit n) (fun _ => .int n)
    | add {W : Type} {c} {Γ : Context W} {a b} (m n : W → Int) :
        Derives inv false Γ a (fun w => .int (m w)) →
        Derives inv false Γ b (fun w => .int (n w)) →
        Derives inv c Γ (.add a b) (fun w => .int (m w + n w))
    | scale {W : Type} {c} {Γ : Context W} {a} (k : Int) (n : W → Int) :
        Derives inv false Γ a (fun w => .int (n w)) →
        Derives inv c Γ (.scale k a) (fun w => .int (k * n w))
    | ctor {W : Type} {c} {Γ : Context W} {k : Ctor} {args : Fin k.arity → Expr}
        (a : W → k.Public) (b : W → k.Hidden) :
        (∀ w, k.guard (a w) (b w)) →
        (∀ i, Derives inv false Γ (args i) (fun w => k.field (a w) (b w) i)) →
        Derives inv c Γ (.ctor k args) (fun w => k.result (a w))
    | app {W : Type} {c} {Γ : Context W} {f a t} (s : Family W) :
        Derives inv false Γ f (fun w => .arr (s w) (t w)) →
        Derives inv false Γ a s → Derives inv c Γ (.app f a) t
    | abs {W : Type} {c} {Γ : Context W} {n} {p : Fin n → Pat} {m : Fin n → Nat}
        {l r : (i : Fin n) → Fin (m i) → Expr} {e : Fin n → Expr} (s t : Family W) :
        (∀ i, Arm inv c c Γ (p i) (l i) (r i) (e i) s t) →
        Derives inv c Γ (.abs p m l r e) (fun w => .arr (s w) (t w))
    | assertLe {W : Type} {c} {Γ : Context W} {a b e t} (m n : W → Int) :
        Derives inv false Γ a (fun w => .int (m w)) →
        Derives inv false Γ b (fun w => .int (n w)) →
        (∀ w, m w ≤ n w) → Derives inv false Γ e t →
        Derives inv c Γ (.assertLe a b e) t
    | assertEq {W : Type} {c} {Γ : Context W} {a b e t} (u : Family W) :
        Derives inv false Γ a u → Derives inv false Γ b u →
        Derives inv false Γ e t → Derives inv c Γ (.assertEq a b e) t
    | letIn {W : Type} {c} {Γ : Context W} {p rhs e t} (s : Family W) :
        Derives inv false Γ rhs s → Arm inv false c Γ p Fin.elim0 Fin.elim0 e s t →
        Derives inv c Γ (.letIn p rhs e) t
    | letRec {W : Type} {c} {Γ : Context W} {x} {σ : Scheme} {rhs e t} :
        Expr.RecValue (some x) rhs → (∃ u, σ u) →
        Derives inv true (fun z : Extension (fun _ : W => σ) => under Γ x σ z.base)
          rhs Extension.fresh →
        Derives inv c (under Γ x σ) e t →
        Derives inv c Γ (.letRec x σ rhs e) t

  inductive Arm (inv : Invariant) : {W : Type} → Bool → Bool → Context W → Pat →
      {m : Nat} → (Fin m → Expr) → (Fin m → Expr) → Expr → Family W → Family W → Prop where
    | arm {W : Type} {recv c} {Γ : Context W} {p m} {l r : Fin m → Expr}
        {e} {s t : Family W} (P : MatchWorld inv recv p s → GuardIndices m → Prop) :
        (e = .reject ∨ ∀ w, p.Fits (s w)) →
        (∀ z, ∃ g, P z g) →
        (∀ j, Derives inv false (fun z : Extension P => matched Γ z.base)
          (l j) (fun z => .int (z.fresh.1 j))) →
        (∀ j, Derives inv false (fun z : Extension P => matched Γ z.base)
          (r j) (fun z => .int (z.fresh.2 j))) →
        Derives inv c (fun z : {z : Extension P // passes z.fresh} => matched Γ z.val.base)
          e (fun z => t z.val.base.base) →
        Arm inv recv c Γ p l r e s t
end

end InvarGenT.Context

namespace InvarGenT.Context

variable {inv : Invariant} {W : Type} {Γ : Context W} {c : Bool} {e : Expr} {t : Family W}

theorem Derives.realize (d : Derives inv c Γ e t) :
    ∀ w, Typed inv c (Γ w) e (t w) := by
  induction d using Derives.rec
    (motive_2 := fun {_} recv c Γ p {_} l r e s t _ =>
      ∀ w, Clause inv recv c (Γ w) p l r e (s w) (t w)) with
  | hide P total _ ih =>
    intro w
    obtain ⟨a, h⟩ := total w
    exact ih ⟨(w, a), h⟩
  | equ eq _ ih => intro w; rw [← eq w]; exact ih w
  | absurd bad => exact fun w => (bad w).elim
  | var h => exact fun w => .var (h w)
  | lit n => exact fun _ => .lit n
  | add _ _ _ _ i j => exact fun w => .add (i w) (j w)
  | scale k _ _ i => exact fun w => .scale k (i w)
  | ctor a b guard _ ih => exact fun w => .ctor (a w) (b w) (guard w) fun i => ih i w
  | app _ _ _ fi ai => exact fun w => .app (fi w) (ai w)
  | abs _ _ _ ih => exact fun w => .abs fun i => ih i w
  | assertLe _ _ _ _ h _ ia ib ie => exact fun w => .assertLe (ia w) (ib w) (h w) (ie w)
  | assertEq _ _ _ _ ia ib ie => exact fun w => .assertEq (ia w) (ib w) (ie w)
  | letIn _ _ _ ir ie => exact fun w => .letIn (ir w) (ie w)
  | letRec safe sat _ _ ir ie =>
    exact fun w => .letRec safe (fun u h => ir ⟨(w, u), h⟩) sat (ie w)
  | arm P fit total _ _ _ left right body w =>
    refine .arm (fit.imp_right (fun h => h w)) ?_
    intro Δ bind facts
    obtain ⟨g,h⟩ := total ⟨(w, Δ), bind, facts⟩
    let z : Extension P := ⟨(⟨(w, Δ), bind, facts⟩, g), h⟩
    exact .guards g.1 g.2 (fun j => left j z) (fun j => right j z)
      fun le => body ⟨z,le⟩

end InvarGenT.Context
