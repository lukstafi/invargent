import JCA.Tiling.Arrays

namespace JCA.Tiling

variable {n m : Nat} {B : Type}

/-- Coordinates have the low bit first. The final carry is discarded. -/
def inc : Bits → Bits
  | [] => []
  | false::xs => true::xs
  | true::xs => false::inc xs

@[simp] theorem inc_length (p : Bits) : (inc p).length = p.length := by
  induction p with
  | nil => rfl
  | cons b p ih => cases b <;> simp [inc,ih]

def address (n : Nat) : Nat → Bits
  | 0 => List.replicate n false
  | i+1 => inc (address n i)

@[simp] theorem address_length (n i : Nat) : (address n i).length = n := by
  induction i <;> simp_all [address]

/-- Stop at the first zero or carry through to the wraparound class.
    The number of classes grows by one per bit. -/
inductive Carry : Nat → Type where
  | wrap : Carry 0
  | stop {n : Nat} : Carry (n+1)
  | more {n : Nat} (c : Carry n) : Carry (n+1)

namespace Carry

def path {n : Nat} : Carry n → Bool → Bits
  | wrap, _ => []
  | stop, b => [b]
  | more c, b => (!b)::c.path b

theorem length (c : Carry n) (b : Bool) :
    (c.path b).length = (c.path false).length := by
  induction c <;> simp_all [path]

theorem bound (c : Carry n) : (c.path false).length ≤ n := by
  induction c <;> simp_all [path]

theorem step (c : Carry n) (tail : Bits)
    (len : (c.path false).length + tail.length = n) :
    inc (c.path false ++ tail) = c.path true ++ tail := by
  induction c with
  | wrap => simp [path] at len; simp [len,path,inc]
  | stop => rfl
  | more c ih =>
    simp only [path,List.length_cons] at len
    simp [path,inc,ih (by omega)]

theorem cover (p : Bits) (h : p.length = n) :
    ∃ (c : Carry n) (tail : Bits), p = c.path false ++ tail := by
  subst n
  induction p with
  | nil => exact ⟨.wrap,[],rfl⟩
  | cons b p ih =>
    cases b with
    | false => exact ⟨.stop,p,rfl⟩
    | true =>
      obtain ⟨c,t,eq⟩ := ih
      exact ⟨.more c,t,congrArg (List.cons true) eq⟩

end Carry

structure Domino (B : Type) (m : Nat) where
  horizontal : B → B → Prop
  vertical : B → B → Prop
  word : Fin m → B

namespace Domino
variable (D : Domino B m)

/-- The first index is x, the second y. Only lists of length n matter. -/
structure Tiled (n : Nat) (G : Bits → Bits → B) : Prop where
  horizontal : ∀ x y : Bits, x.length = n → y.length = n → D.horizontal (G x y) (G (inc x) y)
  vertical : ∀ x y : Bits, x.length = n → y.length = n → D.vertical (G x y) (G x (inc y))
  initial : ∀ i : Fin m, G (address n i.val) (address n 0) = D.word i

def legal (v : Bool) : B → B → Prop := if v then D.vertical else D.horizontal

end Domino

def stage (n : Nat) (v : Bool) : Fin (n+1) := if v then Fin.last n else 0

def pin (n : Nat) (i : Nat) := address n i ++ address n 0

@[simp] theorem pin_length (n i : Nat) : (pin n i).length = n+n := by simp [pin]

abbrev Boards (n : Nat) (B : Type) := Fin (n+1) → Bits → B

/-- The jth rotation moves the last address bit to the front.
    At stages 0 and n the first n bits describe x and y respectively. -/
structure Layout (D : Domino B m) (W : Boards n B) : Prop where
  rotate : ∀ (j : Fin n) (b : Bool) (p : Bits), p.length = n+n-1 →
    W j.succ (b::p) = W j.castSucc (p++[b])
  edges : ∀ (v : Bool) (c : Carry n) (p : Bits), p.length = n+n-(c.path false).length →
    D.legal v (W (stage n v) (c.path false ++ p)) (W (stage n v) (c.path true ++ p))
  initial : ∀ i : Fin m, W 0 (pin n i.val) = D.word i

namespace Layout
variable {D : Domino B m} {W : Boards n B}

/-- After as many rotations as there are bits in x, the whole x block
    has moved from the end of the original address to the front. -/
theorem rotated (ok : Layout D W) (x y : Bits) (j : Fin (n+1))
    (hx : x.length = j.val) (hy : x.length + y.length = n+n) :
    W j (x++y) = W 0 (y++x) := by
  induction x generalizing j y with
  | nil =>
    have zero : j = 0 := Fin.ext hx.symm
    simp [zero]
  | cons b x ih =>
    simp only [List.length_cons] at hx hy
    let i : Fin n := ⟨x.length,by omega⟩
    have step : j = i.succ := Fin.ext hx.symm
    rw [step,List.cons_append,ok.rotate i b _ (by simp; omega)]
    rw [List.append_assoc,ih (y++[b]) i.castSucc rfl (by simp; omega)]
    simp

theorem neighbor (ok : Layout D W) (v : Bool) (x y : Bits)
    (hx : x.length = n) (hy : y.length = n) :
    D.legal v (W (stage n v) (x++y)) (W (stage n v) (inc x++y)) := by
  obtain ⟨c,t,rfl⟩ := Carry.cover x hx
  rw [List.length_append] at hx
  rw [c.step t hx,List.append_assoc,List.append_assoc]
  exact ok.edges v c _ (by simp; omega)

theorem tiled (ok : Layout D W) : D.Tiled n (fun x y => W 0 (x++y)) where
  horizontal x y hx hy := ok.neighbor false x y hx hy
  vertical x y hx hy := by
    have h := ok.neighbor true y x hy hx
    unfold stage Domino.legal at h
    simp only [if_true] at h
    rw [ok.rotated y x _ hy (by omega),ok.rotated (inc y) x _ (by simpa) (by simp [hy,hx])] at h
    exact h
  initial := ok.initial

end Layout

def spin (n : Nat) (G : Bits → Bits → B) : Boards n B := fun j p =>
  let q := p.drop j.val ++ p.take j.val
  G (q.take n) (q.drop n)

theorem spin_at (G : Bits → Bits → B) (v : Bool) (x y : Bits)
    (hx : x.length = n) (hy : y.length = n) :
    spin n G (stage n v) (x++y) = if v then G y x else G x y := by
  have take (z w : Bits) (h : z.length = n) : (z++w).take n = z := h ▸ List.take_left
  have drop (z w : Bits) (h : z.length = n) : (z++w).drop n = w := h ▸ List.drop_left
  cases v <;> simp [spin,stage,take x y hx, drop x y hx,take y x hy,drop y x hy]

theorem Domino.Tiled.layout {D : Domino B m} {G : Bits → Bits → B} (h : D.Tiled n G) :
    Layout D (spin n G) where
  rotate j b p len := by
    have le : j.val ≤ p.length := by omega
    simp [spin,List.take_append_of_le_length le,List.drop_append_of_le_length le]
  edges v c p len := by
    let k := n-(c.path false).length
    have bound := c.bound
    have split : p = p.take k ++ p.drop k := (List.take_append_drop k p).symm
    have x : (c.path false).length + (p.take k).length = n := by
      simp only [List.length_take,k]; omega
    have y : (p.drop k).length = n := by simp only [List.length_drop,k]; omega
    rw [split,← List.append_assoc,← List.append_assoc,← c.step _ x]
    have lx : (c.path false ++ p.take k).length = n := by simpa using x
    rw [spin_at _ _ _ _ lx y,spin_at _ _ _ _ (by simpa using lx) y]
    cases v
    · exact h.horizontal _ _ lx y
    · exact h.vertical _ _ y lx
  initial i :=
    (spin_at G false (address n i.val) (address n 0) (by simp) (by simp)).trans (h.initial i)

theorem layout_iff (D : Domino B m) (n : Nat) :
    (∃ W : Boards n B, Layout D W) ↔ ∃ G, D.Tiled n G := by
  constructor
  · rintro ⟨_,ok⟩; exact ⟨_,ok.tiled⟩
  · rintro ⟨_,ok⟩; exact ⟨_,ok.layout⟩

end JCA.Tiling
