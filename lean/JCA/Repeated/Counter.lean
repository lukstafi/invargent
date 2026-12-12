import JCA.Repeated.Rules
import JCA.Repeated.Monotone

namespace JCA.Repeated.Rules
open Binary

variable {G H : Type} {L : Layout (G ⊕ Unit)} {k : Nat} (R : Rules L k)

def fallback (j : Nat) : Ground L :=
  if h : 0 < j ∧ j ≤ k then R.right ⟨j-1,by omega⟩ else R.base

@[simp] theorem fallback_mode (i : Fin k) : R.fallback (mode i) = R.right i := by
  have le : i.val + 1 ≤ k := i.isLt
  simp [fallback,mode,le]

def baseModel : Model G (Ground L) where
  fallback := R.fallback
  ops := assemble R.base

def data (d : H → Raw) (x : H) := decode L R.baseModel.project (d x) 0

abbrev Value (L : Layout (G ⊕ Unit)) := Ground L × Nat

/-- A bad head cannot reach the target by directed rewriting. This is
    a proof device, so no decision procedure for reachability is used. -/
noncomputable def bad (goal x : Ground L) : Nat := by
  classical
  exact if R.Reach x goal then 0 else 1

noncomputable def counter (goal : Ground L) : Algebra (G ⊕ Unit) (Value L) where
  fallback j := (R.fallback j,0)
  op
    | .inl g, xs => (assemble R.base g (xs.map Prod.fst), 0)
    | .inr _, [x,y] => (y.1, y.2 + R.bad goal x.1)
    | .inr _, _ => (R.fallback 0,0)

def Related (x y : Value L) := R.Reach x.1 y.1 ∧ x.2 ≤ y.2

theorem first (goal : Ground L) : Hom (R.counter goal) R.baseModel.project Prod.fst where
  fallback _ := rfl
  op g xs := by
    cases g with
    | inl => rfl
    | inr =>
      match xs with
      | [] | [_] | [_,_] | _::_::_::_ => rfl

theorem head (goal : Ground L) (d : H → Raw) (s : Source L H) :
    (decode L (R.counter goal) (encode L d s) 0).1 = fill (R.data d) s := by
  rw [Hom.decode L (R.first goal),project_encode L _ (assemble R.base) (fun _ _ => rfl),
    fold_assemble]
  rfl

theorem closed (goal p : Ground L) : decode L (R.counter goal) (code L p) 0 = (p,0) := by
  have same (q : Ground L) : fill (R.data (H := Empty) Empty.elim) q = q := by
    induction q with
    | hole x => exact x.elim
    | node g args ih => simp only [fill,ih]
  apply Prod.ext ((R.head goal Empty.elim p).trans (same p))
  cases p with
  | hole x => exact x.elim
  | node g args =>
    change (decode L (R.counter goal) (code L (.node g args)) 0).2 = 0
    unfold code
    rw [encode,decode_suffix L _ (Nat.zero_le _) _ _ (by simp [rank])]
    rfl

theorem bad_mono (goal x y : Ground L) (h : R.Reach x y) : R.bad goal x ≤ R.bad goal y := by
  unfold bad
  split
  · exact Nat.zero_le _
  · rename_i no
    split
    · rename_i yes; exact (no (.trans h yes)).elim
    · exact Nat.le_refl _

theorem original {X : Type} (g : G) (xs : List X) (f w : X → Ground L)
    (rel : ∀ x ∈ xs, R.Reach (f x) (w x)) :
    R.Reach (assemble R.base g (xs.map f)) (assemble R.base g (xs.map w)) := by
  simp only [assemble,List.length_map]
  split
  · apply Reach.node
    intro i
    simp only [List.getElem_map]
    exact rel _ (List.getElem_mem ..)
  · exact .refl _

theorem monotone (goal : Ground L) : Monotone (R.counter goal) R.Related where
  refl a := ⟨.refl _,Nat.le_refl _⟩
  op := by
    intro X s xs f w reach
    cases s with
    | inl g =>
      refine ⟨?_,Nat.le_refl _⟩
      simp only [counter,List.map_map,Function.comp_def]
      exact R.original g xs _ _ (fun x m => (reach x m).1)
    | inr =>
      match xs with
      | [x,y] =>
        have relX := reach x (by simp)
        have relY := reach y (by simp)
        exact ⟨relY.1,Nat.add_le_add relY.2 (R.bad_mono goal _ _ relX.1)⟩
      | [] | [_] | _::_::_::_ => exact ⟨.refl _,Nat.le_refl _⟩

end JCA.Repeated.Rules
