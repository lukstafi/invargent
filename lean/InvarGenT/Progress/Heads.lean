import InvarGenT.Progress.Symbolic

namespace InvarGenT.Progress.Screen
open Indexed View

def same (d e : Decl) : Bool :=
  d.tag == e.tag && d.result == e.result && d.guard == e.guard &&
    d.arity == e.arity && List.ofFn d.field == List.ofFn e.field

theorem same_iff (d e : Decl) : same d e ↔ d = e := by
  constructor
  · intro yes
    cases d with
    | mk tag result guard n fields =>
      cases e with
      | mk tag' result' guard' n' fields' =>
        simp only [same,Bool.and_eq_true,beq_iff_eq] at yes
        obtain ⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,eq⟩ := yes
        have fe : fields = fields' := by
          funext i
          have hit := congrArg (fun xs : List TypeExpr => xs[i.val]?) eq
          simpa [List.getElem?_ofFn,i.isLt] using hit
        rw [fe]
  · rintro rfl
    simp [same]

inductive Head where
  | any
  | integer
  | block (d : Decl)

def sketch (d : Decl) (ρ : Val) :=
  View.block (d.ctor.result (Indexed.val ρ d.result)) d.ctor
    (fun i => .leaf ((d.field i).eval ρ))

def Head.describes (ρ : Val) (a : View) : Head → Prop
  | .any => True
  | .integer => a.root = .int (ρ 0)
  | .block d => a = sketch d ρ

def Head.locals (head : Head) : Arm → Option Indexed.Locals
  | .wild => some []
  | .bind x =>
    match head with
    | .integer => some [(x,.int (.var 0))]
    | _ => some []
  | .unpack d ys =>
    match head with
    | .block c => if same c d then some (d.bind ys) else none
    | _ => none

theorem closed_computation {e m} (ok : Computes [] e m) (Δ : Bindings) : Computes Δ e m := by
  induction ok with
  | lit => exact .lit _
  | var eq => contradiction
  | add _ _ l r => exact .add l r
  | scale _ _ ih => exact .scale _ ih

theorem locate {head : Head} {a ρ arm Γ} (view : head.describes ρ a)
    (eq : head.locals arm = some Γ) :
    ∃ Δ, Capture arm.erase a Δ ∧
      ∀ e m, Computes (ground ρ Γ) e m → Computes Δ e m := by
  cases arm with
  | wild => cases eq; exact ⟨_,.wild,fun _ _ => id⟩
  | bind x =>
    cases head with
    | integer =>
      cases eq
      refine ⟨_,.bind,fun _ _ h => ?_⟩
      change a.root = .int (ρ 0) at view
      rw [view]
      exact h
    | any | block =>
      cases eq
      exact ⟨_,.bind,fun _ _ h => closed_computation h _⟩
  | unpack d ys =>
    cases head with
    | any | integer => contradiction
    | block c =>
      simp only [Head.locals] at eq
      split at eq
      · rename_i test
        have sameCtor := (same_iff ..).mp test
        subst d
        cases eq
        change a = sketch c ρ at view
        subst a
        refine ⟨ground ρ (c.bind ys),?_,fun _ _ => id⟩
        rw [Decl.read_fields]
        exact .block fun _ => .bind
      · contradiction

end InvarGenT.Progress.Screen
