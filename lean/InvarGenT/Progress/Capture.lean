import InvarGenT.Progress.Views

namespace InvarGenT.Progress
open Runtime

/-- Enough observations for a pattern, independent of the argument. -/
inductive FitsDepth : Nat → Pat → Prop where
  | wild {d} : FitsDepth d .wild
  | bind {d x} : FitsDepth d (.bind x)
  | both {d p q} : FitsDepth d p → FitsDepth d q → FitsDepth d (.both p q)
  | block {d} {k : Ctor} {ps : Fin k.arity → Pat} :
      (∀ i, FitsDepth d (ps i)) → FitsDepth (d+1) (.ctor k ps)

namespace View

/-- Matching on views records the type of each binding. Shadowed names
    retain the same order as in the operational match. -/
inductive Capture : Pat → View → Bindings → Prop where
  | wild {a} : Capture .wild a []
  | bind {x a} : Capture (.bind x) a [(x,a.root)]
  | both {p q a Δ Θ} : Capture p a Δ → Capture q a Θ → Capture (.both p q) a (Δ ++ Θ)
  | block {t} {k : Ctor} {ps : Fin k.arity → Pat} {xs : Fin k.arity → View}
      {parts : Fin k.arity → Bindings} :
      (∀ i, Capture (ps i) (xs i) (parts i)) →
      Capture (.ctor k ps) (.block t k xs) (gather parts)

variable {V : Type} {heap : Heap V} {mode : Mode} {inv : Invariant} {ext : External}

theorem Capture.matching {R : Relation V} {p a Δ v} (h : Capture p a Δ)
    (view : Describes heap R v a) : ∃ vs, Matches heap p v vs ∧ Aligned R vs Δ := by
  induction h generalizing v with
  | wild => exact ⟨_,.wild _,.nil⟩
  | bind => exact ⟨_,.bind ..,.cons view.typed .nil⟩
  | both _ _ l r =>
    obtain ⟨_,p,hp⟩ := l view
    obtain ⟨_,q,hq⟩ := r view
    exact ⟨_,.both p q,hp.append hq⟩
  | block _ ih =>
    cases view with
    | block _ eq children =>
      obtain ⟨vs,h⟩ := Classical.skolem.mp fun i => ih i (children i)
      exact ⟨_,.block eq (fun i => (h i).1),Aligned.fields (fun i => (h i).2)⟩

theorem no_plain_block {v t k fields} (typed : HasAt mode inv ext heap v t)
    (eq : heap v = .block k fields) (p : plain t) : False := by
  have frame := typed.observe
  rw [eq] at frame
  cases frame with
  | block a =>
    obtain ⟨_,_,_,h⟩ := k.datatype a
    rw [h] at p
    exact p

theorem capture_of {declared possible} {d p v vs}
    (deep : FitsDepth d p) (matched : Matches heap p v vs)
    {t a} (legal : Legal declared possible d t a)
    (view : Describes heap (HasAt mode inv ext heap) v a) :
    ∃ Δ, Capture p a Δ ∧ Aligned (HasAt mode inv ext heap) vs Δ := by
  induction matched generalizing d t a with
  | wild => exact ⟨_,.wild,.nil⟩
  | bind => exact ⟨_,.bind,.cons view.typed .nil⟩
  | both _ _ l r =>
    cases deep with
    | both dl dr =>
      obtain ⟨_,hl,al⟩ := l dl legal view
      obtain ⟨_,hr,ar⟩ := r dr legal view
      exact ⟨_,.both hl hr,al.append ar⟩
  | block eq _ ih =>
    cases deep with
    | block enough =>
      cases legal with
      | scalar _ plain => exact (no_plain_block view.typed eq plain).elim
      | block _ _ _ _ sub =>
        cases view with
        | block _ same children =>
          cases eq.symm.trans same
          obtain ⟨_,h⟩ := Classical.skolem.mp fun i => ih i (enough i) (sub i) (children i)
          exact ⟨_,.block fun i => (h i).1,Aligned.fields fun i => (h i).2⟩

end View
end InvarGenT.Progress
