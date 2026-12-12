import JCA.Restricted.Dispatch

namespace JCA.Restricted.Flat
open Programs Pattern

variable {S X Y H B : Type} {r : S → Nat} (P : Program r X)

/-- A constructor may copy each field once or ignore it. Every
    non-variable public index must be a constant. -/
def Tests :=
  ∀ i, Linear P.xs.items (intro P i) ∧ ∀ x, Decision.height (intro P i x) ≤ 1

def tests [∀ i, DecidableEq (P.β i)] :=
  [false,true].all fun i =>
    decide ((P.xs.items.flatMap fun x => (intro P i x).vars).Nodup) &&
    P.xs.items.all fun x => decide (Decision.height (intro P i x) ≤ 1)

theorem tests_iff [∀ i, DecidableEq (P.β i)] : tests P = true ↔ Tests P := by
  simp [tests,Tests,Linear,P.xs.complete,Bool.forall_bool]

theorem nullary {s : S} {p : Fin (r s) → Pattern r H}
    (h : Decision.height (node s p) ≤ 1) : r s = 0 := by
  have none := (Decision.height_iff _).mpr h
  apply Classical.byContradiction
  intro pos
  exact none ⟨0,Nat.pos_of_ne_zero pos⟩

/-- Replace every nullary symbol by R, keeping parameters open. -/
def skeleton : P.Term H → P.Term H
  | hole x => hole x
  | node s p => if P.rank s = 0 then P.result else node s fun i => skeleton (p i)

def project : P.Ty → P.Ty
  | .node s args => if P.rank s = 0 then P.R else .node s (fun i => project (args i))

def cap : P.Ty → P.Ty
  | .node s args => if P.rank s = 0 then .node s args else P.R

@[simp] theorem project_cap (v : P.Ty) : project P (cap P v) = P.R := by
  cases v with
  | node s p =>
    rw [cap]; split
    · rename_i h; rw [project,if_pos h]
    · rfl

theorem skeleton_eval (q : P.Term H) (θ : H → P.Ty) :
    (skeleton P q).eval (fun x => project P (θ x)) = project P (q.eval θ) := by
  induction q with
  | hole => rfl
  | node s p ih =>
    rw [eval,skeleton,project]
    split
    · exact P.result_eval _
    · rw [eval]; exact congrArg _ (funext ih)

theorem skeleton_sub (p : P.Term H) (f : H → P.Term B) :
    skeleton P (p.sub f) = (skeleton P p).sub (fun h => skeleton P (f h)) := by
  induction p with
  | hole => rfl
  | node s p ih =>
    rw [sub,skeleton,skeleton]
    split
    · simp only [Program.result,sub]
      congr 1; funext i; exact nomatch i
    · rw [sub]; exact congrArg _ (funext ih)

def outline (p : P.Term H) := (skeleton P p).eval (fun _ => P.R)

theorem cap_eval (p : P.Term H) (θ : H → P.Ty) :
    project P (p.eval (fun x => cap P (θ x))) = outline P p := by
  simp only [← skeleton_eval,project_cap,outline]

theorem same_nullary {s : Symbol S} {p : P.Term H} {θ : H → P.Ty}
    {f : Fin (P.rank s) → P.Ty} (n : P.rank s = 0) (e : p.eval θ = .node s f) :
    p.eval (fun x => cap P (θ x)) = .node s f := by
  cases p with
  | hole x => rw [eval] at e; rw [eval,e,cap,if_pos n]
  | node b p =>
    have same := (Tree.node.inj e).1
    subst b
    rw [eval]
    congr 1; funext i; have := i.isLt; omega

def Hidden (i : Bool) (y : P.β i) := ¬ ∃ x, occurs y (intro P i x)

/-- A witness may use only constants for each parameter. Every hidden
    field can also be set to R before invoking relevance. -/
theorem capped (flat : Tests P) {Q : X → P.Term H} (ok : Accept P Q) (i : Bool) :
    ∃ c, (∀ x, outline P (Q x) = project P ((good P i x).eval c)) ∧
      ∀ y, Hidden P i y → (use P i y).eval c = P.R := by
  classical
  obtain ⟨g,⟨θ,f⟩,ρ,h⟩ := (ok i).1
  let v x := (Q x).eval (fun y => cap P (θ y))
  have openCase : inst (intro P i) v := by
    apply (inst_iff P.R P.xs _ (flat i).1 v).mpr
    intro x
    have hx := (f x).symm.trans (h x)
    have le := (flat i).2 x
    cases e : intro P i x with
    | hole => trivial
    | node s p =>
      rw [e,eval] at hx
      rw [e] at le
      unfold v
      rw [same_nullary P (nullary le) hx]
      exact seen _ ρ
  obtain ⟨b,e⟩ := openCase
  let d : P.β i → P.Ty := fun y => if Hidden P i y then P.R else b y
  have same : v = P.introIndices i d := by
    funext x
    exact (e x).trans (congr_eval _ fun y o =>
      (if_neg (show ¬ Hidden P i y from fun bad => bad ⟨x,o⟩)).symm)
  obtain ⟨c,k⟩ := (ok i).2 _ ⟨_,fun _ => rfl⟩ d same
  refine ⟨c,?_,fun y a => (k y).symm.trans (if_pos a)⟩
  intro x
  rw [eval_good,← show d = P.useIndices i c from funext k,← same]
  exact (cap_eval P _ θ).symm

end JCA.Restricted.Flat
