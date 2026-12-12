import JCA.GuardRun.Comparison

namespace JCA.GuardRun
open Words Normalize DAG
variable {A X B : Type} [DecidableEq A] [DecidableEq X] [DecidableEq B]

private def advance (x y : GuardVar A X B) (ys : List (GuardVar A X B))
    (next : Unit → Run (ys.finIdxOf? x) (10*mass ys + 1)) :
    Run ((y::ys).finIdxOf? x) (10*mass (y::ys) + 1) :=
  let cmp := compareName y x
  if h : cmp.result then
    ⟨some ⟨0,Nat.succ_pos _⟩,cmp.ticks + 1,
      by rw [List.finIdxOf?_cons,← cmp.correct,if_pos h],
      by have := cmp.bound; rw [mass_cons]; omega⟩
  else
    let tail := next ()
    ⟨tail.result.map Fin.succ,cmp.ticks + tail.ticks + 2,
      by rw [List.finIdxOf?_cons,← cmp.correct,if_neg h,tail.correct],
      by
        have cmpLe := cmp.bound
        have prev := tail.bound
        have pos := positive y
        rw [mass_cons]
        omega⟩

/-- Return the first occurrence, charging work only up to the match. -/
def search (x : GuardVar A X B) : (xs : List (GuardVar A X B)) →
    Run (xs.finIdxOf? x) (10*mass xs + 1)
  | [] => Run.unit none
  | y::ys => advance x y ys (fun _ => search x ys)

def rate (w : Nat) := 10*w + 2

def expr (xs : List (GuardVar A X B)) :
    (e : Expr A (GuardVar A X B)) →
    Run (Number.expr xs e) (rate (mass xs) * e.length + 1)
  | [] => Run.unit []
  | .inl a :: e =>
    ((Run.unit (Sum.inl a : A ⊕ Fin xs.length)).both (expr xs e) List.cons).change
      (by rfl) |>.weaken (by rw [List.length_cons,Nat.mul_succ]; unfold rate; omega)
  | .inr x :: e =>
    let push := fun i : Option (Fin xs.length) => fun tail =>
      match i with
      | some j => Sum.inr (α := A) j :: tail
      | none => tail
    ((search x xs).both (expr xs e) push).change (by
      unfold Number.expr
      simp only [List.filterMap_cons]
      cases xs.finIdxOf? x <;> rfl) |>.weaken
        (by rw [List.length_cons,Nat.mul_succ]; unfold rate; omega)

def rename (xs : List (GuardVar A X B)) :
    (es : System A (GuardVar A X B)) →
    Run (es.map fun e => (Number.expr xs e.1,Number.expr xs e.2))
      (rate (mass xs) * symbols es + 4*es.length + 1)
  | [] => Run.unit []
  | (l,r)::es =>
    let head := (expr xs l).both (expr xs r) Prod.mk
    (head.both (rename xs es) List.cons).weaken (by
      rw [List.length_cons,show symbols ((l,r)::es) = l.length + r.length + symbols es from rfl,
        Nat.mul_add,Nat.mul_add]
      omega)

end JCA.GuardRun
