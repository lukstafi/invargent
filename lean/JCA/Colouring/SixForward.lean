import JCA.Colouring.Six

namespace JCA.Colouring.Six
open Pattern
variable {S : Type} {rank : S → Nat} {n m : Nat} (b : Bool) (K : Kit rank)

def body (n : Nat) (choice : Fin m → Fin 6) : Pattern rank (Idx n) :=
  K.pack ((indices m).map fun e => hole (h n b (choice e)))

def index (i : Idx n) := if b then i.val else i.val - 6

theorem index_x (v : Fin n) : index b (x b v) = v.val := by
  cases b <;> simp [index,x]

theorem x_ne_y (v : Fin n) : x b v ≠ y n := by
  cases b <;> simp [x,y,Fin.ext_iff] <;> omega

instance (n : Nat) (i : Idx n) : Decidable (U n b i) := by unfold U; infer_instance

def strategy (colour : Fin n → Fin 3) (choice : Fin m → Fin 6) : Terms rank n :=
  fun i =>
    if U n b i then hole i
    else if i = y n then body b K n choice
    else if lt : index b i < n then lift (K.colour (colour ⟨_,lt⟩))
    else lift K.atom

variable (colour : Fin n → Fin 3) (choice : Fin m → Fin 6)

theorem scope : Strategy (U n b) (strategy b K colour choice) := by
  constructor
  · intro i hi; exact if_pos hi
  · intro j out i occ
    rw [strategy,if_neg out] at occ
    split at occ
    · rename_i eq
      subst j
      obtain ⟨p,mem,hp⟩ := (K.occurs_pack _ _).mp occ
      obtain ⟨e,_,rfl⟩ := List.mem_map.mp mem
      cases (show i = h n b (choice e) from hp)
      exact early b _
    · split at occ <;> exact (no_lift _ _ occ).elim

@[simp] theorem at_x (v : Fin n) : strategy b K colour choice (x b v) =
    lift (K.colour (colour v)) := by
  rw [strategy,if_neg (vertex_output b v),if_neg (x_ne_y b v)]
  simp [index_x,v.isLt]

@[simp] theorem at_y : strategy b K colour choice (y n) = body b K n choice := by
  rw [strategy,if_neg (y_output b),if_pos rfl]

theorem places (θ : Env rank n) :
    read (strategy b K colour choice) θ (y n) =
      K.seq ((indices m).map (fun e => θ (h n b (choice e)))) := by
  simp [read,body,eval,Function.comp_def]

variable (G : Graph n m)

theorem complete (ok : G.Colourable) : Answer b K G := by
  obtain ⟨c,proper⟩ := ok
  let j := fun e => slot (c (G.src e)) (c (G.dst e))
  let B := strategy b K c j
  have s : Strategy (U n b) B := scope b K c j
  refine (one_iff K.alphabet _ _ _).mpr ⟨B,s,⟨_,active b K s K.atom⟩,?_⟩
  intro θ premise
  have values := (pre b K _).mp premise
  apply (post b K G _).mpr
  rw [places]
  congr 1
  apply List.map_congr_left
  intro e _
  rw [← read_early b s θ,values]
  simp only [Kit.input,Kit.raw,j,arc_complete _ _ (proper e),B,read,at_x,eval_lift]

/-- FSCD prop:colouring (2). Setting b to false gives ∀⁶∃*∀.
    Setting b to true makes the vertex colours leading data. -/
theorem reduction : Answer b K G ↔ G.Colourable := ⟨sound b K G,complete b K G⟩

end JCA.Colouring.Six
