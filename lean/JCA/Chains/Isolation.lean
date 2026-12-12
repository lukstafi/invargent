import JCA.Chains.Forward

namespace JCA.Chains
variable {I C X : Type}

/-- Neither a tuple nor a mixture of colours can denote source data. -/
def Pure (i : I) : Closed I C → Prop
  | .node (.atom j _) _ => i = j
  | .node .fork xs => Pure i (xs ⟨0,by simp [arity]⟩) ∧ Pure i (xs ⟨1,by simp [arity]⟩)
  | _ => False

/-- Forget colours. The arbitrary default at a tuple is harmless only
    after purity has excluded both tuple constructors. -/
def erase (a : C) : Closed I C → Data C
  | .node (.atom _ c) _ => .leaf c
  | .node .fork xs => .fork (erase a (xs ⟨0,by simp [arity]⟩)) (erase a (xs ⟨1,by simp [arity]⟩))
  | _ => .leaf a

@[simp] theorem pure_copy (i j : I) (t : Data C) : Pure i (copy j t) ↔ i = j := by
  induction t with
  | leaf => rfl
  | fork l r ih jh =>
    change (Pure i (copy j l) ∧ Pure i (copy j r)) ↔ _
    rw [ih,jh,and_self]

@[simp] theorem erase_copy (a : C) (i : I) (t : Data C) : erase a (copy i t) = t := by
  induction t with
  | leaf => rfl
  | fork l r ih jh =>
    change Data.fork (erase a (copy i l)) (erase a (copy i r)) = _
    rw [ih,jh]

theorem recover (a : C) {i : I} {t : Closed I C} (h : Pure i t) :
    copy i (erase a t) = t := by
  induction t with
  | hole x => exact x.elim
  | node g xs ih =>
    cases g with
    | atom j c =>
      cases (show i = j from h)
      rw [erase,copy,atom]
      congr 1; funext k; exact nomatch k
    | nil | cell => exact h.elim
    | fork =>
      rw [erase,copy,fork]
      congr 1
      funext k
      have size : k.val < 2 := k.isLt
      have pair : k = ⟨0,by simp [arity]⟩ ∨ k = ⟨1,by simp [arity]⟩ := by
        simp only [Fin.ext_iff]; omega
      rcases pair with rfl | rfl
      · exact ih _ h.1
      · exact ih _ h.2

namespace System
variable [DecidableEq I] [DecidableEq C] {R : System I C X} {first : I}
    {s t : Closed I C}

/-- E ∪ D preserves purity of every colour. -/
theorem purity (i : I) (h : R.Conv first .colour s t) : Pure i s ↔ Pure i t := by
  refine induction_conv (fun a b => Pure i a ↔ Pure i b)
    (fun _ => Iff.rfl) Iff.symm Iff.trans ?_ ?_ h
  · intro r _ active
    cases r with
    | use => simp [Rule.left,Rule.right]
    | drop => rfl
    | squash j => exact ⟨fun h => h.1,fun h => ⟨h,h⟩⟩
    | forget => contradiction
  · intro g xs ys _ ih
    cases g with
    | fork => exact and_congr (ih _) (ih _)
    | _ => rfl

/-- Even ill-shaped substitutes have equal erasures under S. -/
theorem sync_erase (h : R.Conv first .synchronize s t) :
    erase R.base s = erase R.base t := by
  refine induction_conv (fun a b => erase R.base a = erase R.base b)
    (fun _ => rfl) Eq.symm Eq.trans ?_ ?_ h
  · intro r _ active
    cases r with
    | forget => rfl
    | _ => contradiction
  · intro g xs ys _ ih
    cases g with
    | fork => rw [erase,erase,ih,ih]
    | _ => rfl

/-- A test conversion preserves colour. In that colour the erased
    conversion uses only the original rules of the selected goal. -/
theorem isolation (i : I) (h : R.Conv first .test s t) :
    (Pure i s ↔ Pure i t) ∧
      (Pure i s → Equates (R.rules i) (erase R.base s) (erase R.base t)) := by
  refine induction_conv (fun a b => (Pure i a ↔ Pure i b) ∧
    (Pure i a → Equates (R.rules i) (erase R.base a) (erase R.base b)))
    (fun _ => ⟨Iff.rfl,fun _ => .refl _⟩)
    (fun e => ⟨e.1.symm,fun p => .symm (e.2 (e.1.mpr p))⟩)
    (fun e f => ⟨e.1.trans f.1,fun p => .trans (e.2 p) (f.2 (e.1.mp p))⟩) ?_ ?_ h
  · intro r ok active
    cases r with
    | use j e =>
      simp only [Rule.left,Rule.right,pure_copy,erase_copy,iff_self,true_and]
      intro eq
      subst j
      exact .hyp e ok
    | _ => contradiction
  · intro g xs ys _ ih
    cases g with
    | fork =>
      rw [Pure,Pure,erase,erase]
      exact ⟨and_congr (ih _).1 (ih _).1,
        fun p => .fork ((ih _).2 p.1) ((ih _).2 p.2)⟩
    | _ => exact ⟨Iff.rfl,fun _ => .refl _⟩

theorem test_iff (i : I) (l r : Data C) :
    R.Conv first .test (copy i l) (copy i r) ↔ Equates (R.rules i) l r := by
  refine ⟨?_,R.lift_test first i⟩
  intro h
  simpa using (isolation i h).2 ((pure_copy i i l).mpr rfl)

theorem colour_iff (i : I) :
    R.Conv first .colour t (atom i R.base) ↔ Pure i t := by
  constructor
  · intro h; exact (purity i h).mpr rfl
  · intro p
    have h := R.collapse first i (erase R.base t)
    rwa [recover R.base p] at h

end System
end JCA.Chains
