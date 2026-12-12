import JCA.Tiling.Promise

namespace JCA.Tiling.Diagonal

variable {n : Nat}

abbrev Tile := Bool × Bool

/-- The left bit is current. The right bit is the previous current bit
    in this row, and the next current bit in this column. -/
def domino : Domino Tile 0 where
  horizontal x y := y.2 = x.1
  vertical x y := y.1 = x.2
  word i := nomatch i

def line (x y : Bits) : Tile := (decide (x = y), decide (x = inc y))

theorem inc_inj {p q : Bits} (h : inc p = inc q) : p = q := by
  induction p generalizing q with
  | nil =>
    cases q with
    | nil => rfl
    | cons b q => cases b <;> contradiction
  | cons b p ih =>
    cases q with
    | nil => cases b <;> contradiction
    | cons a q =>
      cases b <;> cases a <;> simp [inc] at h ⊢
      · exact h
      · exact ih h

theorem inc_eq (x y : Bits) : inc x = inc y ↔ x = y :=
  ⟨inc_inj,congrArg inc⟩

theorem tiled (n : Nat) : domino.Tiled n line where
  horizontal x y _ _ := by
    change decide (inc x = inc y) = decide (x = y)
    simp [inc_eq]
  vertical _ _ _ _ := rfl
  initial i := nomatch i

def blank : Tile := (false,false)
def head (b : Bool) : Tile := if b then (false,true) else (true,false)
def mark (x : Tile) (p : Bits) := if p = address p.length 0 then x else blank

@[simp] theorem mark_zero (x : Tile) : mark x [] = x := rfl
@[simp] theorem mark_left (x : Tile) (p : Bits) : mark x (false::p) = mark x p := by
  simp [mark,address,List.replicate_succ]
@[simp] theorem mark_right (x : Tile) (p : Bits) : mark x (true::p) = blank := by
  simp [mark,address,List.replicate_succ]
@[simp] theorem mark_blank (p : Bits) : mark blank p = blank := by simp [mark]

theorem initial (b : Bool) (p : Bits) (len : p.length = n) :
    line (b::p) (address (n+1) 0) = mark (head b) p := by
  unfold mark
  rw [len]
  cases b <;> by_cases h : p = List.replicate n false <;>
    simp [line,head,blank,address,List.replicate_succ,inc,h]

theorem unsigned_lt (p : Bits) : unsigned p < 2^p.length := by
  induction p with
  | nil => decide
  | cons b p ih => cases b <;> rw [unsigned,List.length_cons,Nat.pow_succ] <;> omega

theorem unsigned_inj {x y : Bits} (len : x.length = y.length)
    (eq : unsigned x = unsigned y) : x = y := by
  induction x generalizing y with
  | nil => simpa using len.symm
  | cons b x ih =>
    cases y with
    | nil => contradiction
    | cons a y =>
      have h := ih (Nat.succ.inj len)
      cases b <;> cases a <;> rw [unsigned,unsigned] at eq
      · exact congrArg _ (h (by omega))
      · omega
      · omega
      · exact congrArg _ (h (by omega))

theorem address_unsigned (p : Bits) (h : p.length = n) : address n (unsigned p) = p := by
  subst n
  exact unsigned_inj (address_length _ _) (address_value _ _ (unsigned_lt p))

/-- The compact row pins the whole trajectory. We need only the
    current bit to distinguish the columns. -/
theorem diagonal {G : Bits → Bits → Tile} (ok : domino.Tiled n G)
    (row : ∀ x : Bits, x.length = n → G x (address n 0) = line x (address n 0))
    (x y : Bits) (hx : x.length = n) (hy : y.length = n) :
    (G x y).1 = decide (x = y) := by
  have rowAt (j : Nat) : ∀ x : Bits, x.length = n →
      (G x (address n j)).1 = decide (x = address n j) := by
    induction j with
    | zero =>
      intro p hp
      rw [row p hp];rfl
    | succ j ih =>
      intro p hp
      let back : Bits → Bits := fun p => p.map (!·)
      have reverse (q : Bits) : inc (back (inc (back q))) = q := by
        induction q with
        | nil => rfl
        | cons b q ih =>
          have inv : back (back q) = q := by simp [back,List.map_map,Function.comp_def]
          cases b
          · change false :: inc (back (inc (back q))) = false :: q
            rw [ih]
          · change true :: back (back q) = true :: q
            rw [inv]
      let q := back (inc (back p))
      have eq : inc q = p := reverse p
      have short : q.length = n := by rw [← inc_length,eq,hp]
      have a : (G p (inc (address n j))).1 = (G p (address n j)).2 :=
        ok.vertical p _ hp (address_length _ _)
      have b : (G (inc q) (address n j)).2 = (G q (address n j)).1 :=
        ok.horizontal q _ short (address_length _ _)
      rw [address,a,← eq,b,ih _ short]
      simp [inc_eq]
  have h := rowAt (unsigned y) x hx
  rwa [address_unsigned y hy] at h

end JCA.Tiling.Diagonal
