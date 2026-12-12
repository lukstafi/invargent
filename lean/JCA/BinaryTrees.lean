import JCA.Quotient

namespace JCA.Binary
open BinaryJCA.OneConstant JCA.BinaryMarker

variable {X Y Z G I H : Type}

/-- The earlier note shares syntax with a two-constant construction.
    Exclude its spare letter b from the binary instance and its witnesses. -/
@[simp] def One : Bin X → Prop
  | .a | .hole _ => True
  | .b => False
  | .fork l r => One l ∧ One r

def Occurs (x : X) : Bin X → Prop
  | .a | .b => False
  | .hole y => x = y
  | .fork l r => Occurs x l ∨ Occurs x r

def nodes : Bin X → Nat
  | .fork l r => nodes l + nodes r + 1
  | _ => 1

theorem sub_comp (t : Bin X) (σ : X → Bin Y) (τ : Y → Bin Z) :
    (t.sub σ).sub τ = t.sub (fun x => (σ x).sub τ) := by
  induction t <;> simp_all [BinaryJCA.Tree.sub]

theorem sub_agree (t : Bin X) (σ τ : X → Bin Y)
    (agree : ∀ x, Occurs x t → σ x = τ x) : t.sub σ = t.sub τ := by
  induction t with
  | a | b => rfl
  | hole x => exact agree x rfl
  | fork l r ih jh =>
    rw [BinaryJCA.Tree.sub, BinaryJCA.Tree.sub,
      ih (fun x h => agree x (Or.inl h)), jh (fun x h => agree x (Or.inr h))]

theorem size_sub {x : X} {t : Bin X} (h : Occurs x t) (σ : X → Bin Y) :
    nodes (σ x) ≤ nodes (t.sub σ) := by
  induction t with
  | a | b => exact h.elim
  | hole y => cases (show x = y from h); exact Nat.le_refl _
  | fork l r ih jh =>
    rw [BinaryJCA.Tree.sub, nodes]
    cases h with
    | inl hl => have := ih hl; omega
    | inr hr => have := jh hr; omega

theorem one_sub {t : Bin X} {σ : X → Bin Y} (h : One t)
    (images : ∀ x, Occurs x t → One (σ x)) : One (t.sub σ) := by
  induction t with
  | a => trivial
  | b => exact h.elim
  | hole x => exact images x rfl
  | fork l r ih jh => exact ⟨ih h.1 (fun x hx => images x (.inl hx)),
      jh h.2 (fun x hx => images x (.inr hx))⟩

def constTree (t : Raw) : Bin X := t.sub Empty.elim

@[simp] theorem sub_constTree (t : Raw) (σ : X → Bin Y) :
    (constTree t).sub σ = constTree t := by
  unfold constTree
  rw [sub_comp]
  congr 1
  funext x; exact x.elim

@[simp] theorem const_raw (t : Raw) : (constTree t : Raw) = t := by
  induction t with
  | hole x => exact x.elim
  | fork l r ih jh => unfold constTree at *; simp only [BinaryJCA.Tree.sub, ih, jh]
  | _ => rfl

@[simp] theorem one_const (t : Raw) : One (constTree t : Bin X) ↔ One t := by
  unfold constTree
  induction t with
  | hole x => exact x.elim
  | fork l r ih jh => exact and_congr ih jh
  | _ => rfl

@[simp] theorem one_label (i : Nat) : One (label i : Bin X) := by
  induction i <;> simp_all [label, generator]

@[simp] theorem one_pack (xs : List (Bin X)) : One (pack xs) ↔ ∀ x ∈ xs, One x := by
  induction xs <;> simp_all [pack, generator]

@[simp] theorem one_macro (i : Nat) (xs : List (Bin X)) :
    One (makeMacro i xs) ↔ ∀ x ∈ xs, One x := by simp [makeMacro]

@[simp] theorem one_wrap (i n : Nat) (t : Bin X) : One (wrap i n t) ↔ One t := by
  induction n generalizing i <;> simp_all [wrap]

@[simp] theorem one_suffix (L : Layout X) (j : Nat) (g : X) (xs : List (Bin Y)) :
    One (suffix L j g xs) ↔ ∀ x ∈ xs, One x := by simp [suffix]

@[simp] theorem one_mark (id payload : Bin X) :
    One (mark id payload) ↔ One id ∧ One payload := by simp [mark, generator]

@[simp] theorem one_patch (k : Nat) (xs : List (Bin X)) (u : Bin X) :
    One (patched k xs u) ↔ One u ∧ ∀ x ∈ xs, One x := by
  cases k <;> simp [patched, spineTag]

theorem size_pack {t : Bin X} {xs : List (Bin X)} (mem : t ∈ xs) :
    nodes t < nodes (pack xs) := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rw [pack, nodes, nodes]
    rcases List.mem_cons.mp mem with rfl | h
    · omega
    · have := ih h; omega

variable {L : Layout (G ⊕ I)}

theorem one_encode {d : H → Bin X} (ok : ∀ x, One (d x)) (p : Source L H) :
    One (encode L d p) := by
  induction p with
  | hole x => exact ok x
  | node g xs ih =>
    rw [encode, one_suffix]
    intro x mem
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp mem
    exact ih i

@[simp] theorem one_code (p : Ground L) : One (code L p) :=
  one_encode (fun x => x.elim) p

@[simp] theorem one_cut (j : Nat) (p : Ground L) : One (cut L j p) := by
  cases p with
  | hole x => exact x.elim
  | node g xs =>
    rw [cut, one_suffix]
    intro x mem
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp mem
    exact one_code _

@[simp] theorem one_cell (i : I) (u v : Bin X) : One (cell L i u v) ↔ One u ∧ One v := by
  simp [cell]

end JCA.Binary
