import JCA.Colouring.Size
import JCA.Decision.FastCases

/- Round 27's three-block colouring reduction (∃ⁿ ∀ᵐ ∃²): vertex coordinates are
   initial data before all edge inputs, while y and z follow all inputs.
   Also checks both Pins (∀ᵐ ∃ⁿ⁺²) and PinsData (∃ⁿ ∀ᵐ ∃²) against the
   one-implication three-block and input-only conventions in JCA.Decision.Active. -/

namespace JCA.Colouring.PinsData
open Pattern

variable {S : Type} {rank : S → Nat} {n m : Nat}

abbrev Idx (n m : Nat) := Fin (n + m + 2)
abbrev Terms (rank : S → Nat) (n m : Nat) := Bodies rank (n + m + 2)
abbrev Env (rank : S → Nat) (n m : Nat) := Val rank (n + m + 2)

def x (m : Nat) (v : Fin n) : Idx n m := ⟨v.val, by omega⟩
def h (n : Nat) (e : Fin m) : Idx n m := ⟨n + e.val, by omega⟩
def y (n m : Nat) : Idx n m := ⟨n + m, by omega⟩
def z (n m : Nat) : Idx n m := ⟨n + m + 1, by omega⟩

def U (n m : Nat) (i : Idx n m) : Prop := n ≤ i.val ∧ i.val < n + m

def D (rank : S → Nat) (n m : Nat) : Constraint rank (Idx n m) :=
  [⟨hole (y n m), hole (z n m)⟩]

variable (K : Kit rank) (G : Graph n m)

def C : Constraint rank (Idx n m) :=
  ⟨hole (y n m), lift (K.page m)⟩ ::
    (indices m).map fun e =>
      ⟨hole (h n e), K.pair (lift K.tag) (K.pair (hole (x m (G.src e))) (hole (x m (G.dst e))))⟩

theorem shape : (D rank n m).length = 1 ∧ (C K G).length = m + 1 := by simp [D, C]

theorem pre (g : Env rank n m) : Holds (D rank n m) g ↔ g (y n m) = g (z n m) := by
  simp [Holds, D, eval]

theorem post (g : Env rank n m) : Holds (C K G) g ↔ g (y n m) = K.page m ∧
    ∀ e, g (h n e) = K.pin (g (x m (G.src e))) (g (x m (G.dst e))) := by
  simp [Holds, C, eval, Kit.pin]

def Answer (K : Kit rank) (G : Graph n m) := One (U n m) (D rank n m) (C K G)

theorem copied {B : Terms rank n m} (scope : Strategy (U n m) B)
    (θ : Env rank n m) (e : Fin m) : read B θ (h n e) = θ (h n e) := by
  unfold read
  rw [scope.1 (h n e) ⟨Nat.le_add_right n e.val, by simp [h]⟩, eval]

theorem used {B : Terms rank n m} (scope : Strategy (U n m) B)
    (θ : Env rank n m) (active : Holds (D rank n m) (read B θ))
    (relevant : ∀ ρ, Holds (D rank n m) (read B ρ) → Holds (C K G) (read B ρ))
    (e : Fin m) : occurs (h n e) (B (y n m)) ∨ occurs (h n e) (B (z n m)) := by
  apply Classical.byContradiction
  intro absent
  let ρ := fun i => if i = h n e then K.atom else θ i
  have same (i : Idx n m) (no : ¬ occurs (h n e) (B i)) :
      read B ρ i = read B θ i := by
    apply congr_eval
    intro j hj
    exact if_neg (show j ≠ h n e from fun eq => no (eq ▸ hj))
  have ok : Holds (D rank n m) (read B ρ) := by
    rw [pre, same _ (fun occ => absent (.inl occ)), same _ (fun occ => absent (.inr occ))]
    exact (pre _).mp active
  have edge := ((post K G _).mp (relevant ρ ok)).2 e
  rw [copied scope] at edge
  have atom : ρ (h n e) = K.atom := if_pos rfl
  rw [atom] at edge
  exact K.atom_ne _ _ edge

theorem sound (ans : Answer K G) : G.Colourable := by
  obtain ⟨B, scope, ⟨θ, active⟩, relevant⟩ := (one_iff K.alphabet _ _ _).mp ans
  obtain ⟨page, edge⟩ := (post K G _).mp (relevant θ active)
  have sy : K.Safe (read B θ (y n m)) := by rw [page]; exact K.safe_page m
  have sz : K.Safe (read B θ (z n m)) := by rw [← (pre _).mp active]; exact sy
  apply K.extract G (fun v => read B θ (x m v))
  intro e
  have ok : K.Safe (θ (h n e)) := by
    rcases used K G scope θ active relevant e with mem | mem
    · exact K.safe_occurs mem sy
    · exact K.safe_occurs mem sz
  have eq := edge e
  rw [copied scope] at eq
  rw [eq] at ok
  exact K.safe_pin ok

def entry (n : Nat) (e : Fin m) (j i : Fin 6) : Pattern rank (Idx n m) :=
  if i = j then hole (h n e) else lift (K.ticket i)

def body (n : Nat) (choice : Fin m → Fin 6) : Pattern rank (Idx n m) :=
  K.pack ((indices m).map fun e =>
    K.pack ((indices 6).map (entry K n e (choice e))))

theorem body_scope (n : Nat) (choice : Fin m → Fin 6) {i : Idx n m}
    (occ : occurs i (body K n choice)) : U n m i := by
  obtain ⟨p, mem, hp⟩ := (K.occurs_pack _ _).mp occ
  obtain ⟨e, _, rfl⟩ := List.mem_map.mp mem
  obtain ⟨q, mq, hq⟩ := (K.occurs_pack _ _).mp hp
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp mq
  unfold entry at hq
  split at hq
  · cases (show i = h n e from hq)
    exact ⟨Nat.le_add_right n e.val, by simp [h]⟩
  · exact (no_lift _ _ hq).elim

theorem marked (choice : Fin m → Fin 6) (θ : Env rank n m) :
    (body K n choice).eval θ = K.page m ↔ ∀ e, θ (h n e) = K.ticket (choice e) := by
  simp only [body, Kit.page, Kit.palette, K.eval_pack, List.map_map, Function.comp_def]
  constructor
  · intro eq e
    have row := K.map_inj eq e (mem_indices e)
    have cell := K.map_inj row (choice e) (mem_indices _)
    simpa [entry, eval] using cell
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
    if lt : i.val < n then lift (K.colour (colour ⟨i.val, lt⟩))
    else if i.val < n + m then hole i
    else if i.val = n + m then body K n choice
    else lift (K.page m)

theorem scope (colour : Fin n → Fin 3) (choice : Fin m → Fin 6) :
    Strategy (U n m) (strategy K colour choice) := by
  constructor
  · intro i hi
    unfold strategy
    have h1 := hi.1
    rw [dif_neg (by omega), if_pos hi.2]
  · intro j out i occ
    unfold strategy at occ
    by_cases hlt : j.val < n
    · rw [dif_pos hlt] at occ
      exact (no_lift _ _ occ).elim
    · rw [dif_neg hlt] at occ
      have hmid : ¬ j.val < n + m := fun h => out ⟨by omega, h⟩
      rw [if_neg hmid] at occ
      split at occ
      · have ui := body_scope K n choice occ
        refine ⟨ui, ?_⟩
        show i.val < j.val
        have := ui.2
        omega
      · exact (no_lift _ _ occ).elim

@[simp] theorem at_x (colour : Fin n → Fin 3) (choice : Fin m → Fin 6) (v : Fin n) :
    strategy K colour choice (x m v) = lift (K.colour (colour v)) := by
  simp [strategy, x]

@[simp] theorem at_y (colour : Fin n → Fin 3) (choice : Fin m → Fin 6) :
    strategy K colour choice (y n m) = body K n choice := by
  have h1 : ¬ (y n m).val < n := by simp [y]
  have h2 : ¬ (y n m).val < n + m := by simp [y]
  have h3 : (y n m).val = n + m := rfl
  rw [strategy, dif_neg h1, if_neg h2, if_pos h3]

@[simp] theorem at_z (colour : Fin n → Fin 3) (choice : Fin m → Fin 6) :
    strategy K colour choice (z n m) = lift (K.page m) := by
  have h1 : ¬ (z n m).val < n := by simp [z]; omega
  have h2 : ¬ (z n m).val < n + m := by simp [z]
  have h3 : (z n m).val ≠ n + m := by simp [z]
  rw [strategy, dif_neg h1, if_neg h2, if_neg h3]

theorem chosen (colour : Fin n → Fin 3) (choice : Fin m → Fin 6) (θ : Env rank n m) :
    Holds (D rank n m) (read (strategy K colour choice) θ) ↔
      ∀ e, θ (h n e) = K.ticket (choice e) := by
  rw [pre]
  simp only [read, at_y, at_z, eval_lift]
  exact marked K choice θ

theorem complete (ok : G.Colourable) : Answer K G := by
  obtain ⟨c, proper⟩ := ok
  let j := fun e => slot (c (G.src e)) (c (G.dst e))
  refine (one_iff K.alphabet _ _ _).mpr ⟨strategy K c j, scope K c j, ?_, ?_⟩
  · let θ : Env rank n m := fun i =>
      if h1 : n ≤ i.val then
        if h2 : i.val < n + m then K.ticket (j ⟨i.val - n, by omega⟩) else K.atom
      else K.atom
    refine ⟨θ, (chosen K c j θ).mpr ?_⟩
    intro e
    have hge : n ≤ (h n e).val := by simp [h]
    have hlt : (h n e).val < n + m := by simp [h]
    simp only [θ, dif_pos hge, dif_pos hlt]
    congr 2
    ext
    simp [h, Nat.add_sub_cancel_left]
  · intro θ active
    have values := (chosen K c j θ).mp active
    apply (post K G _).mpr
    constructor
    · simp only [read, at_y]
      exact (marked K j θ).mpr values
    · intro e
      rw [copied (scope K c j), values]
      simp only [read, at_x, eval_lift, Kit.ticket, j, arc_complete _ _ (proper e)]

/-- Round 27's three-block (∃ⁿ ∀ᵐ ∃²) colouring reduction over any signature
    supplying a Kit, including arbitrary extra symbols in answers. -/
theorem reduction : Answer K G ↔ G.Colourable := ⟨sound K G, complete K G⟩

theorem prefix_equivalence : Answer K G ↔ Pins.Answer K G :=
  (reduction K G).trans (Pins.reduction K G).symm

theorem written_d : written (D rank n m) = 2 := rfl

theorem written_c : written (C K G) = 2 + m * (2 + 47 * rank K.f) := by
  rw [C, written, List.map_cons, List.sum_cons, List.map_map]
  simp only [size_lift, K.page_size, Function.comp_def]
  rw [sum_of_map _ _ (2 + 4 * rank K.f) ?_, length_indices]
  · have hy : size (hole (y n m) : Pattern rank (Idx n m)) = 1 := rfl
    rw [hy, show 47 * rank K.f = 43 * rank K.f + 4 * rank K.f by omega]
    simp only [Nat.mul_add]
    omega
  · intro e
    have h := K.pair_size (lift K.tag)
      (K.pair (hole (x m (G.src e))) (hole (x m (G.dst e))))
    have p := K.pair_size (hole (x m (G.src e))) (hole (x m (G.dst e)))
    simp only [size_lift, Kit.tag_size] at h
    have var (i : Idx n m) : size (hole i : Pattern rank (Idx n m)) = 1 := rfl
    simp only [var] at p ⊢
    omega

theorem size_exact :
    total (n + m + 2) (D rank n m) (C K G) = n + 8 + m * (4 + 47 * rank K.f) := by
  rw [total, written_d, written_c, (shape K G).1, (shape K G).2, Nat.mul_add, Nat.mul_add]
  omega

/-- Round 27's ∃ⁿ ∀ᵐ ∃² prefix satisfies Decision.Active.ThreeBlock. -/
theorem threeBlock : Decision.Active.ThreeBlock (U n m) := by
  intro i hi
  by_cases hlt : i.val < n
  · left
    refine ⟨hi, ?_⟩
    intro j hj hji
    have := hj.1
    change j.val < i.val at hji
    omega
  · right
    intro j hj
    show j.val < i.val
    have h1 := hj.1
    have h2 := hj.2
    have : ¬ (n ≤ i.val ∧ i.val < n + m) := hi
    omega

/-- For any graph with at least one edge, the premise y = z is not input-only
    under t683's Active.Source convention: y is an output after h₀. -/
theorem not_inputOnly (hm : 0 < m) :
    ¬ InputOnly (Decision.Active.Source (U n m)) (D rank n m) := by
  intro hio
  have hy := hio ⟨hole (y n m), hole (z n m)⟩ (.head _) (y n m) (.inl rfl)
  rcases hy with hu | hd
  · have := hu.2
    simp [y] at this
  · have h0u : U n m (h n ⟨0, hm⟩) := ⟨Nat.le_add_right n 0, by simp [h]; omega⟩
    have hlt : h n ⟨0, hm⟩ < y n m := by
      show (h n ⟨0, hm⟩).val < (y n m).val
      simp [h, y]; omega
    exact hd.2 (h n ⟨0, hm⟩) h0u hlt

/-- When m = 0 there are no universal inputs, so every existential is a Datum
    and y = z is vacuously input-only. -/
theorem inputOnly_zero :
    InputOnly (Decision.Active.Source (U n 0)) (D rank n 0) := by
  intro e mem i occ
  rcases List.mem_cons.mp mem with rfl | mem
  · right
    have hi : ¬ U n 0 i := by intro hu; simp only [U] at hu; omega
    exact ⟨hi, fun j hj => by simp only [U] at hj; omega⟩
  · cases mem

end JCA.Colouring.PinsData

namespace JCA.Colouring.Pins
open Pattern

variable {S : Type} {rank : S → Nat} {n m : Nat}

/-- Pins's ∀ᵐ ∃ⁿ⁺² prefix also satisfies Decision.Active.ThreeBlock (with no data). -/
theorem threeBlock : Decision.Active.ThreeBlock (U n m) := by
  intro i hi
  right
  intro j hj
  show j.val < i.val
  have h1 : j.val < m := hj
  have h2 : ¬ i.val < m := hi
  omega

/-- For m > 0, Pins's premise y = z is likewise not input-only. -/
theorem not_inputOnly (hm : 0 < m) :
    ¬ InputOnly (Decision.Active.Source (U n m)) (D rank n m) := by
  intro hio
  have hy := hio ⟨hole (y n m), hole (z n m)⟩ (.head _) (y n m) (.inl rfl)
  rcases hy with hu | hd
  · simp [U, y] at hu
  · have h0u : U n m (h n ⟨0, hm⟩) := by simp [U, h]; omega
    have hlt : h n ⟨0, hm⟩ < y n m := by
      show (h n ⟨0, hm⟩).val < (y n m).val
      simp [h, y]; omega
    exact hd.2 (h n ⟨0, hm⟩) h0u hlt

theorem inputOnly_zero :
    InputOnly (Decision.Active.Source (U n 0)) (D rank n 0) := by
  intro e mem i occ
  rcases List.mem_cons.mp mem with rfl | mem
  · right
    have hi : ¬ U n 0 i := by simp [U]
    exact ⟨hi, fun j hj => by simp [U] at hj⟩
  · cases mem

end JCA.Colouring.Pins
