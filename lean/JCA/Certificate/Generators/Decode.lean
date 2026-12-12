import JCA.Certificate.Generators.Values

namespace JCA.Certificate.Generators
open Pattern Classical
variable {S : Type} {rank : S → Nat} {n : Nat}

variable (z : Zero rank) (ν : Bodies rank n) (A : Fin n → Prop)

/-- Use a generator whenever its value is available in the placeholder's
    scope. Otherwise expose the children of a constructor. An unavailable
    rigid letter is unreachable for values generated from this scope. -/
noncomputable def decode : Term rank n → Term rank n
  | .hole i => if h : ∃ x, A x ∧ ν x = hole i then hole h.choose else z.term
  | .node g args => if h : ∃ x, A x ∧ ν x = node g args then hole h.choose
      else node g (fun j => decode (args j))

theorem scope (t : Term rank n) (x : Fin n) (h : occurs x (decode z ν A t)) :
    A x := by
  induction t with
  | hole i =>
    rw [decode] at h
    split at h
    · rename_i k
      exact (show x = k.choose from h).symm ▸ k.choose_spec.1
    · obtain ⟨j,_⟩ := h
      exact (no_child (n := n) z rfl j).elim
  | node g args ih =>
    rw [decode] at h
    split at h
    · rename_i k
      exact (show x = k.choose from h).symm ▸ k.choose_spec.1
    · obtain ⟨j,hj⟩ := h
      exact ih j hj

theorem generator {t : Term rank n} (h : ∃ x, A x ∧ ν x = t) :
    (decode z ν A t).sub ν = t := by
  cases t <;> rw [decode,dif_pos h,sub] <;> exact h.choose_spec.2

theorem build {g : S} {args : Fin (rank g) → Term rank n}
    (h : ∀ i, (decode z ν A (args i)).sub ν = args i) :
    (decode z ν A (.node g args)).sub ν = node g args := by
  rw [decode]
  split
  · rename_i k; exact k.choose_spec.2
  · simp only [sub,h]

theorem closed_decode {ts : List (Term rank n)} (h : Closed ts) :
    Closed (ts.map (decode z ν A)) := by
  intro g args mem i
  obtain ⟨t,mt,eq⟩ := List.mem_map.mp mem
  cases t with
  | hole x =>
    rw [decode] at eq
    split at eq
    · cases eq
    · exact (no_child z eq.symm i).elim
  | node f children =>
    rw [decode] at eq
    split at eq
    · cases eq
    · cases eq; exact List.mem_map.mpr ⟨_,h mt i,rfl⟩

variable (marks : List (Term rank n)) (μ : Bodies rank n)

/-- The new value of each input is the compression of the old one. -/
noncomputable def inputs (x : Fin n) := shrink z marks (μ x)

/-- The same canonical decoder works for all terms with this scope.
    A value generated before shrinking remains generated afterwards. -/
theorem generated (t : Term rank n) (allowed : ∀ x, occurs x t → A x) :
    (decode z (inputs z marks μ) A (shrink z marks (t.sub μ))).sub (inputs z marks μ) =
      shrink z marks (t.sub μ) := by
  induction t with
  | hole i => exact generator _ _ _ ⟨i,allowed i rfl,rfl⟩
  | node g args ih =>
    rw [sub,shrink]
    split
    · exact build _ _ _ (fun j => ih j (fun x hx => allowed x ⟨j,hx⟩))
    · exact build _ _ _ fun i => (no_child (n := n) z rfl i).elim

/-- A placeholder inherits exactly the *permission* set from its old
    subtree. The resulting term may use fewer variables. -/
noncomputable def fill (t : Term rank n) :=
  decode z (inputs z marks μ) (fun x => occurs x t) (shrink z marks (t.sub μ))

theorem fill_scope {t : Term rank n} {x : Fin n} (h : occurs x (fill z marks μ t)) :
    occurs x t := scope _ _ _ _ x h

theorem fill_eval (t : Term rank n) :
    (fill z marks μ t).sub (inputs z marks μ) = shrink z marks (t.sub μ) :=
  generated _ _ _ _ t fun _ h => h

end JCA.Certificate.Generators
