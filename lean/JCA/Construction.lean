import JCA.Moves
import JCA.Replay

namespace JCA.Binary

variable {X Y G I H : Type} {L : Layout (G ⊕ I)}

theorem occurs_sub {y : Y} {p : Bin X} {θ : X → Bin Y} (h : Occurs y (p.sub θ)) :
    ∃ x, Occurs y (θ x) := by
  induction p with
  | hole x => exact ⟨x,h⟩
  | a | b => exact h.elim
  | fork l r ih jh => exact Or.elim h ih jh

theorem no_const (x : X) (t : Raw) : ¬ Occurs x (constTree t) := by
  intro h
  obtain ⟨z,_⟩ := occurs_sub h
  exact z.elim

namespace Problem

variable {R : Problem L H} {d : H → Raw}

structure Certificate (R : Problem L H) (d : H → Raw) where
  data : ∀ x, One (d x)
  body : (i : I) → Bool → Bin (R.Port i)
  single : ∀ i b, One (body i b)
  checked : ∀ i, (body i true).sub clean =
    cell L i (encode L d (R.lhs i)) ((body i false).sub clean)
  erased : ∀ i θ, Other d θ → (body i true).sub θ = (body i false).sub θ

noncomputable def Solves.certificate {env : H → Ground L} (h : R.Solves env) :
    R.Certificate (fun x => code L (env x)) where
  data x := one_code _
  body i b := if b then (h.lists i).choose else (h.lists i).choose_spec.choose
  single i b := by
    have w := (h.lists i).choose_spec.choose_spec
    cases b
    · exact w.2.1
    · exact w.1
  checked i := (h.lists i).choose_spec.choose_spec.2.2.1
  erased i := (h.lists i).choose_spec.choose_spec.2.2.2

namespace Certificate
variable (C : R.Certificate d)

def port (i : I) (p : R.Port i) : Bin R.Slot := .hole ⟨i,p.1,p.2⟩

def tuple : R.Tuple R.Slot where
  coord
    | .inl x => constTree (d x)
    | .inr (i,b) => (C.body i b).sub (port i)
  slot s := .hole s

theorem single_tuple : C.tuple.Single := by
  refine ⟨?_,fun _ => trivial⟩
  rintro (x | ⟨i,b⟩)
  · exact (one_const _).mpr (C.data x)
  · exact one_sub (C.single i b) (fun _ _ => trivial)

def scope : Scoped C.tuple where
  param s := s
  hole _ := rfl
  unique h := h
  excluded := by
    rintro s (x | ⟨i,b⟩) prot occ
    · exact no_const s (d x) occ
    · change Occurs s ((C.body i b).sub (port i)) at occ
      obtain ⟨p,h⟩ := occurs_sub occ
      change s = ⟨i,p.1,p.2⟩ at h
      subst s
      exact prot ⟨rfl,Nat.le_refl _⟩

theorem inputs (θ : R.Slot → Raw) : (C.tuple.subst θ).inputs = d := by
  funext x
  change (constTree (d x)).sub θ = _
  simp

def localRow (θ : R.Slot → Raw) (i : I) : R.Port i → Raw :=
  fun p => θ ⟨i,p.1,p.2⟩

theorem proof (θ : R.Slot → Raw) (i : I) (b : Bool) :
    (C.tuple.subst θ).proofAt i b = (C.body i b).sub (localRow θ i) :=
  sub_comp _ _ _

theorem answer (D : R.Plan) : Answer D C.tuple where
  single := C.single_tuple
  witness row := ⟨_,C.scope.witness D row C.single_tuple⟩
  relevant := by
    intro row θ _ premise i
    have value (u : R.Use i) (b : Bool) :
        localRow θ i (u,b) = if R.group i = row then .a else
          (Slot.mk i u b).other d (D.identifier ⟨i,u⟩) (D.payload (C.tuple.subst θ) i) := by
      have h := premise ⟨i,u,b⟩
      rw [Plan.value, C.inputs] at h
      exact h
    rw [C.proof, C.proof, C.inputs]
    split
    · rename_i eq
      have same : localRow θ i = clean := by
        funext ⟨u,b⟩
        exact (value u b).trans (if_pos eq)
      rw [same, C.checked]
    · rename_i ne
      apply C.erased
      intro u
      rw [value, value, if_neg ne, if_neg ne]
      rfl

end Certificate

/-- Equivalence for the one-constant binary instance, at tuple-pattern
    semantics. Every layout and plan meeting the specifications works. -/
theorem binary_iff (D : R.Plan) (base : Ground L) :
    (∃ (X : Type) (P : R.Tuple X), Answer D P) ↔ ∃ env, R.Solves env := by
  constructor
  · rintro ⟨_,_,ok⟩
    exact ok.solution base
  · rintro ⟨_,sol⟩
    exact ⟨R.Slot,_,sol.certificate.answer D⟩

end Problem
end JCA.Binary
