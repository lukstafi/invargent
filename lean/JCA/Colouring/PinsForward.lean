import JCA.Colouring.Pins

namespace JCA.Colouring.Pins
open Pattern

variable {S : Type} {rank : S → Nat} {n m : Nat}
variable (K : Kit rank)

/-- Exactly one entry of each palette is replaced. -/
def entry (n : Nat) (e : Fin m) (j i : Fin 6) : Pattern rank (Idx n m) :=
  if i = j then hole (h n e) else lift (K.ticket i)

def body (n : Nat) (choice : Fin m → Fin 6) : Pattern rank (Idx n m) :=
  K.pack ((indices m).map fun e =>
    K.pack ((indices 6).map (entry K n e (choice e))))

theorem body_scope (n : Nat) (choice : Fin m → Fin 6) {i : Idx n m}
    (occ : occurs i (body K n choice)) : U n m i := by
  obtain ⟨p,mem,hp⟩ := (K.occurs_pack _ _).mp occ
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp mem
  obtain ⟨q,mq,hq⟩ := (K.occurs_pack _ _).mp hp
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp mq
  unfold entry at hq
  split at hq
  · cases (show i = h n e from hq); exact e.isLt
  · exact (no_lift _ _ hq).elim

theorem marked (choice : Fin m → Fin 6) (θ : Env rank n m) :
    (body K n choice).eval θ = K.page m ↔ ∀ e, θ (h n e) = K.ticket (choice e) := by
  simp only [body, Kit.page, Kit.palette, K.eval_pack, List.map_map, Function.comp_def]
  constructor
  · intro eq e
    have row := K.map_inj eq e (mem_indices e)
    have cell := K.map_inj row (choice e) (mem_indices _)
    simpa [entry,eval] using cell
  · intro values
    congr 1
    apply List.map_congr_left
    intro e _
    congr 1
    apply List.map_congr_left
    intro j _
    unfold entry
    split
    · rename_i h
      subst j
      exact values e
    · exact eval_lift _ _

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
