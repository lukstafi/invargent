import InvarGenT.Indexed.Constructor

namespace InvarGenT.Indexed
open Symbolic SortModel

/-- Each listed family has the bound zero ≤ the single public index. -/
def invariant (labels : List Nat) : Invariant
  | .data k [] [n] => k ∈ labels → 0 ≤ n
  | _ => True

def bounds (labels : List Nat) : TypeExpr → List Atom
  | .data k n => if k ∈ labels then [.le (.lit (0 : Int)) n] else []
  | _ => []

theorem bounds_iff (labels : List Nat) (ρ : Val) (t : TypeExpr) :
    allHold ρ (bounds labels t) ↔ invariant labels (t.eval ρ) := by
  cases t with
  | data k n => by_cases h : k ∈ labels <;> simp [bounds,h,allHold,TypeExpr.eval,invariant]; rfl
  | _ => simp [allHold,bounds,invariant,TypeExpr.eval]

def facts (labels : List Nat) (c : Bool) (s : TypeExpr) (Δ : Locals) :=
  if c then bounds labels s ++ Δ.flatMap (fun e => bounds labels e.2) else []

theorem all_append (ρ : Val) (ps qs : List Atom) :
    allHold ρ (ps ++ qs) ↔ allHold ρ ps ∧ allHold ρ qs := by
  simp only [allHold,List.forall_mem_append]

theorem all_heads (ρ : Val) {α : Type} (xs : List α) (f : α → List Atom) :
    allHold ρ (xs.flatMap f) ↔ ∀ x ∈ xs, allHold ρ (f x) := by
  induction xs with
  | nil => simp [allHold]
  | cons _ _ ih => rw [List.flatMap_cons,all_append,ih,List.forall_mem_cons]

theorem facts_iff (labels : List Nat) (c : Bool) (s : TypeExpr) (Δ : Locals) (ρ : Val) :
    allHold ρ (facts labels c s Δ) ↔ Facts (invariant labels) c (s.eval ρ) (ground ρ Δ) := by
  cases c with
  | false => simp [allHold,Facts,facts]
  | true =>
    simp only [facts,if_true,all_append,all_heads,bounds_iff,Facts,ground,
      List.forall_mem_map,true_implies]

def apart (xs ys : List Name) := ys.all fun y => !xs.contains y

def clear (xs : List Name) (Γ : Locals) (s : TypeExpr) :=
  apart xs (localNames Γ ++ s.reads)

theorem independent {xs : List Name} {Γ : Locals} {s : TypeExpr}
    (ok : clear xs Γ s) (G : Globals) (ρ τ : Val) :
    env G (update xs ρ τ) Γ = env G ρ Γ ∧ s.eval (update xs ρ τ) = s.eval ρ := by
  have same (y) (m : y ∈ localNames Γ ++ s.reads) : update xs ρ τ y = ρ y :=
    write_out _ _ (by simpa using List.all_eq_true.mp ok y m)
  unfold env
  rw [ground_agree Γ (fun _ m => same _ (List.mem_append_left _ m))]
  exact ⟨rfl,s.agree (fun _ m => same _ (List.mem_append_right _ m))⟩

end InvarGenT.Indexed
