import JCA.Words.Suffix

namespace JCA.Words.Normalize
open Gate
variable {A X : Type}

def emit (i : Nat) : System A X → List (Gate A (X ⊕ Nat))
  | [] => []
  | (e,f) :: es =>
    let j := i + (e.length + 1)
    .copy (.inr i) (.inr j) ::
      (suffix i e ++ suffix j f ++ emit (j + (f.length + 1)) es)

def fill (σ : X → List A) : System A X → List (List A)
  | [] => []
  | (e,f) :: es => values σ e ++ (values σ f ++ fill σ es)

theorem extract {τ : X ⊕ Nat → List A} {i : Nat} {es : System A X}
    (h : All τ (emit i es)) : Satisfies (fun x => τ (.inl x)) es := by
  induction es generalizing i with
  | nil => simp [Satisfies]
  | cons eq es ih =>
    obtain ⟨e,f⟩ := eq
    simp only [emit,all_cons,all_append,Holds] at h
    rw [Satisfies,List.forall_mem_cons]
    exact ⟨(read h.2.1.1).symm.trans (h.1.trans (read h.2.1.2)),ih h.2.2⟩

theorem extend {σ : X → List A} {es : System A X} (h : Satisfies σ es)
    (pre : List (List A)) : All (assigned σ (pre ++ fill σ es)) (emit pre.length es) := by
  induction es generalizing pre with
  | nil => simp [emit,All]
  | cons eq es ih =>
    obtain ⟨e,f⟩ := eq
    obtain ⟨eq,rest⟩ := List.forall_mem_cons.mp h
    have left := write σ pre (values σ f ++ fill σ es) e
    have right := write σ (pre ++ values σ e) (fill σ es) f
    have rhs := lookup σ (pre ++ values σ e) (fill σ es) f
    have tail := ih rest ((pre ++ values σ e) ++ values σ f)
    simp only [fill,emit,all_cons,all_append,Holds,List.length_append,length_values,
      List.append_assoc,Nat.add_assoc] at right rhs tail ⊢
    exact ⟨(lookup σ pre _ e).trans (eq.trans rhs.symm),left,right,tail⟩

theorem normalize (es : System A X) : Feasible (emit 0 es) ↔ Solvable es := by
  constructor
  · rintro ⟨τ,h⟩
    exact ⟨_,extract h⟩
  · rintro ⟨σ,h⟩
    exact ⟨_,extend h []⟩

def symbols (es : System A X) := (es.map fun p => p.1.length + p.2.length).sum

/-- One gate per occurrence, two terminal gates and a copy per equation. -/
theorem gate_count (i : Nat) (es : System A X) :
    (emit i es).length = symbols es + 3 * es.length := by
  induction es generalizing i with
  | nil => rfl
  | cons eq es ih =>
    obtain ⟨e,f⟩ := eq
    simp only [emit,List.length_cons,List.length_append,length_suffix,ih]
    simp only [symbols,List.map_cons,List.sum_cons]
    omega

end JCA.Words.Normalize
