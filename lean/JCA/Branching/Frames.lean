import JCA.Presentation

namespace JCA.Branching
open Pattern

variable {S T X Y I H : Type} {r : S → Nat} {k : T → Nat}

/-- Interpret each source symbol by a target pattern with one slot per
    argument. We will use both erasing and non-erasing interpretations. -/
structure Frames (r : S → Nat) (k : T → Nat) where
  frame : (s : S) → Pattern k (Fin (r s))

namespace Frames

variable (F : Frames r k)

def Keeps : Prop := ∀ s i, occurs i (F.frame s)

def tree : Tree r → Tree k
  | .node s args => (F.frame s).eval (fun i => tree (args i))

def term : Pattern r X → Pattern k X
  | .hole x => .hole x
  | .node s args => (F.frame s).sub (fun i => term (args i))

def eqn (e : Eqn r X) : Eqn k X := ⟨F.term e.lhs, F.term e.rhs⟩

def translate (D : Constraint r X) : Constraint k X := D.map F.eqn

@[simp] theorem length (D : Constraint r X) : (F.translate D).length = D.length := by
  simp [translate]

theorem sub_term (p : Pattern r X) (σ : X → Pattern r Y) :
    (F.term p).sub (fun x => F.term (σ x)) = F.term (p.sub σ) := by
  induction p <;> simp_all [term, sub, sub_sub]

theorem eval_term (p : Pattern r X) (θ : X → Tree r) :
    (F.term p).eval (fun x => F.tree (θ x)) = F.tree (p.eval θ) := by
  induction p <;> simp_all [term, tree, eval, eval_sub]

theorem map_translate (D : Constraint r X) (σ : X → Pattern r Y) :
    (F.translate D).map (Eqn.map fun x => F.term (σ x)) =
      F.translate (D.map (Eqn.map σ)) := by
  simp [translate, List.map_map, Function.comp_def, eqn, Eqn.map, F.sub_term]

theorem occurs_of_term {p : Pattern r X} {x : X} (h : occurs x (F.term p)) : occurs x p := by
  induction p with
  | hole => exact h
  | node g args ih =>
    rw [term, occurs_sub] at h
    obtain ⟨i,_,mem⟩ := h
    exact ⟨i,ih i mem⟩

theorem scope {n : Nat} {U : Fin n → Prop} {P : Fin n → Pattern r H}
    (fresh : Fresh U P) : Fresh U (fun i => F.term (P i)) := by
  intro i hi
  obtain ⟨p,e,h⟩ := fresh i hi
  exact ⟨p,by simp only [e,term],fun j lt occ => h j lt (F.occurs_of_term occ)⟩

theorem holds {D : Constraint r X} {θ : X → Tree r} (h : Holds D θ) :
    Holds (F.translate D) (fun x => F.tree (θ x)) := by
  intro f mem
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp mem
  simp only [eqn,eval_term,h e he]

/-- A non-erasing interpretation preserves every descent of a recorded
    disagreement. It may identify symbols and duplicate arguments. -/
theorem force (keep : F.Keeps) {p q u : Pattern r X} {path x}
    (walk : Walk p q path x u) {θ : X → Tree k}
    (same : (F.term p).eval θ = (F.term q).eval θ) : θ x = (F.term u).eval θ := by
  induction walk with
  | left => exact same
  | right => exact same.symm
  | @down s xs ys i _ _ _ _ ih =>
    rw [term,term,eval_sub,eval_sub] at same
    exact ih (recover (keep s i) same)

/-- The translated bindings hold at every solution of the translated
    premise. We need a run of the source equations only. -/
theorem fixed (keep : F.Keeps) {D : Constraint r X} {ps} (run : Run D ps)
    {θ : X → Tree k} (ok : Holds (F.translate D) θ) :
    ∀ x, (F.term (compose ps x)).eval θ = θ x := by
  induction run with
  | done => exact fun _ => rfl
  | @step D a ps found rest ih =>
    obtain ⟨e,mem,walk⟩ := found
    have eq := F.force keep walk (θ := θ) (ok _ (List.mem_map.mpr ⟨e,mem,rfl⟩))
    have bind : (fun x => (F.term (a.bind x)).eval θ) = θ := by
      funext x
      unfold Pivot.bind
      split
      · rename_i h; subst x; exact eq.symm
      · rfl
    have next : Holds (F.translate (D.map (Eqn.map a.bind))) θ := by
      rw [← F.map_translate, holds_map, bind]
      exact ok
    intro x
    rw [compose, ← F.sub_term, eval_sub, funext (ih next)]
    exact congrFun bind x

theorem entail (A : Alphabet r) (keep : F.Keeps) {D C : Constraint r X}
    {η : X → Tree r} (sat : Holds D η) (h : ∀ g, Holds D g → Holds C g)
    (θ : X → Tree k) (ok : Holds (F.translate D) θ) : Holds (F.translate C) θ := by
  obtain ⟨ps,run,_⟩ := guided _ sat _ (covered D)
  have eq := (run.mgu.entails A).mp h
  have same := funext (F.fixed keep run ok)
  intro f mem
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp mem
  have forced := congrArg (fun t => (F.term t).eval θ) (eq e he)
  simpa only [eqn,← F.sub_term,eval_sub,same] using forced

end Frames
end JCA.Branching

namespace JCA.Branching.Frames
open Pattern

variable {S T X B H I : Type} {r : S → Nat} {k : T → Nat}
  (F : Frames r k) (A : Alphabet r) (keep : F.Keeps)
  {D C : I → Constraint r X}

private def both (E : Constraint r (X ⊕ B)) (D : Constraint r X) :=
  E ++ D.map (Eqn.map fun x => hole (.inl x))

private theorem both_iff (E : Constraint r (X ⊕ B)) (D : Constraint r X)
    (g : X ⊕ B → Tree r) :
    Holds (both E D) g ↔ Holds E g ∧ Holds D (fun x => g (.inl x)) := by
  have union (E U : Constraint r (X ⊕ B)) : Holds (E ++ U) g ↔ Holds E g ∧ Holds U g := by
    simp [Holds, or_imp, forall_and]
  rw [both,union,holds_map]
  rfl

private theorem translate_both (E : Constraint r (X ⊕ B)) (D : Constraint r X) :
    F.translate (both E D) = both (F.translate E) (F.translate D) := by
  unfold both
  have append (L M : Constraint r (X ⊕ B)) :
      F.translate (L ++ M) = F.translate L ++ F.translate M := List.map_append
  rw [append, ← F.map_translate]
  rfl

private theorem split_g (g : X ⊕ B → Tree r) :
    Sum.elim (fun x => g (.inl x)) (fun b => g (.inr b)) = g := by
  funext z
  cases z <;> rfl

include A keep

/-- Transport an answer as equations, including its hidden variables.
    Neither the index family nor the ambient variable type needs a cover. -/
theorem equations {E : Constraint r (X ⊕ B)} (h : Answers D C (projects E)) :
    Answers (fun i => F.translate (D i)) (fun i => F.translate (C i))
      (projects (F.translate E)) := by
  intro i
  obtain ⟨⟨g,⟨b,ext⟩,sat⟩,rel⟩ := h i
  have bothSat := (both_iff E (D i) (Sum.elim g b)).mpr ⟨ext,sat⟩
  have bothRel (θ : X ⊕ B → Tree r) (ok : Holds (both E (D i)) θ) :
      Holds (both E (C i)) θ := by
    obtain ⟨eq,pre⟩ := (both_iff _ _ _).mp ok
    exact (both_iff _ _ _).mpr ⟨eq,rel _ ⟨fun y => θ (.inr y), by rwa [split_g]⟩ pre⟩
  constructor
  · have witness := F.holds bothSat
    rw [translate_both,both_iff] at witness
    let v := fun x => F.tree (Sum.elim g b x)
    exact ⟨fun x => v (.inl x),⟨fun y => v (.inr y), by
      rw [split_g v]; exact witness.1⟩,witness.2⟩
  · rintro g' ⟨b',ext'⟩ pre
    have next := F.entail A keep bothSat bothRel (Sum.elim g' b')
    rw [translate_both,translate_both,both_iff,both_iff] at next
    exact (next ⟨ext',pre⟩).2

theorem hasAnswer (h : HasAnswer D C) :
    HasAnswer (fun i => F.translate (D i)) (fun i => F.translate (C i)) := by
  obtain ⟨B,E,ok⟩ := h
  exact ⟨B,_,F.equations A keep ok⟩

theorem patterns {P : X → Pattern r H} (h : Answers D C (inst P)) :
    Answers (fun i => F.translate (D i)) (fun i => F.translate (C i))
      (inst fun x => F.term (P x)) := by
  intro i
  obtain ⟨⟨g,⟨η,eq⟩,sat⟩,rel⟩ := h i
  rw [funext eq] at sat
  have fixed := (holds_map _ P η).mpr sat
  have imp (θ : H → Tree r) (ok : Holds ((D i).map (Eqn.map P)) θ) :
      Holds ((C i).map (Eqn.map P)) θ :=
    (holds_map ..).mpr (rel _ ⟨θ,fun _ => rfl⟩ ((holds_map ..).mp ok))
  constructor
  · exact ⟨_,⟨fun x => F.tree (η x),fun x => (F.eval_term (P x) η).symm⟩,F.holds sat⟩
  · rintro g' ⟨θ,eq'⟩
    rw [funext eq']
    have test := F.entail A keep fixed imp θ
    rwa [← F.map_translate,← F.map_translate,holds_map,holds_map] at test

theorem hasPrefixAnswer {n : Nat} {U : Fin n → Prop} {D C : I → Constraint r (Fin n)}
    (target : Alphabet k) (h : HasPrefixAnswer U D C) :
    HasPrefixAnswer U (fun i => F.translate (D i)) (fun i => F.translate (C i)) := by
  obtain ⟨H,P,fresh,ok⟩ := (prefix_patterns U A D C).mp h
  exact (prefix_patterns U target _ _).mpr ⟨H,_,F.scope fresh,F.patterns A keep ok⟩

end JCA.Branching.Frames
