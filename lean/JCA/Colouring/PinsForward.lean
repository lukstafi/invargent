import JCA.Colouring.Pins

namespace JCA.Colouring.Pins
open Pattern

variable {S : Type} {rank : S → Nat} {n m : Nat}
variable (K : Kit rank)

abbrev body (n : Nat) (choice : Fin m → Fin 6) :=
  MarkedPage.body K (h n) choice

theorem body_scope (n : Nat) (choice : Fin m → Fin 6) {i : Idx n m}
    (occ : occurs i (body K n choice)) : U n m i := by
  obtain ⟨e, rfl⟩ := MarkedPage.body_scope K (h n) choice occ
  exact e.isLt

theorem marked (choice : Fin m → Fin 6) (θ : Env rank n m) :
    (body K n choice).eval θ = K.page m ↔ ∀ e, θ (h n e) = K.ticket (choice e) :=
  MarkedPage.marked K (h n) choice θ

def strategy (colour : Fin n → Fin 3) (choice : Fin m → Fin 6) : Terms rank n m :=
  fun i =>
    if lt : i.val < m then hole i
    else if eq : i.val = m then body K n choice
    else if ez : i.val = m + 1 then lift (K.page m)
    else lift (K.colour (colour ⟨i.val - (m+2),by have := i.isLt; omega⟩))

variable (colour : Fin n → Fin 3) (choice : Fin m → Fin 6)

theorem scope : Strategy (U n m) (strategy K colour choice) := by
  constructor
  · intro i hi
    exact dif_pos hi
  · intro j out i occ
    have ge : ¬j.val < m := out
    unfold strategy at occ
    split at occ
    · contradiction
    · split at occ
      · have lt := body_scope K n choice occ
        refine ⟨lt,?_⟩
        unfold U at lt; omega
      · split at occ <;> exact (no_lift _ _ occ).elim

@[simp] theorem at_y : strategy K colour choice (y n m) = body K n choice := by
  simp [strategy,y]

@[simp] theorem at_z : strategy K colour choice (z n m) = lift (K.page m) := by
  simp [strategy,z, show ¬ m + 1 < m by omega]

@[simp] theorem at_x (v : Fin n) :
    strategy K colour choice (x m v) = lift (K.colour (colour v)) := by
  have ge : ¬ (x m v).val < m := by simp [x]; omega
  have ne : (x m v).val ≠ m := by simp [x]; omega
  have nz : (x m v).val ≠ m + 1 := by simp [x]; omega
  rw [strategy,dif_neg ge,dif_neg ne,dif_neg nz]
  simp [x,Nat.add_sub_cancel_left]

theorem chosen (θ : Env rank n m) :
    Holds (D rank n m) (read (strategy K colour choice) θ) ↔
      ∀ e, θ (h n e) = K.ticket (choice e) := by
  rw [pre]
  simp only [read,at_y,at_z,eval_lift]
  exact marked K choice θ

variable (G : Graph n m)

theorem complete (ok : G.Colourable) : Answer K G := by
  obtain ⟨c,proper⟩ := ok
  let j := fun e => slot (c (G.src e)) (c (G.dst e))
  refine (one_iff K.alphabet _ _ _).mpr ⟨strategy K c j,scope K c j,?_,?_⟩
  · let θ : Env rank n m := fun i =>
      if lt : i.val < m then K.ticket (j ⟨i.val,lt⟩) else K.atom
    refine ⟨θ,(chosen K c j θ).mpr ?_⟩
    intro e
    exact dif_pos e.isLt
  · intro θ active
    have values := (chosen K c j θ).mp active
    apply (post K G _).mpr
    constructor
    · simp only [read,at_y]
      exact (marked K j θ).mpr values
    · intro e
      rw [copied (scope K c j),values]
      simp only [read,at_x,eval_lift,Kit.ticket,j,arc_complete _ _ (proper e)]

/-- FSCD prop:colouring (1), including arbitrary constructor terms in
    answers, even when the signature contains additional symbols. -/
theorem reduction : Answer K G ↔ G.Colourable := ⟨sound K G,complete K G⟩

end JCA.Colouring.Pins
