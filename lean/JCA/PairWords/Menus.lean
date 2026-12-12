import JCA.PairWords.High

namespace JCA.PairWords
open Words Wire
open Groups (Port)
variable {S A : Type} {rank : S → Nat} {m k n : Nat}

def Own (i : Fin n) (a : Key n) := a = .old i ∨ ∃ t, a = .link i t

def accepts (gs : Fin k → Gate A (Fin m)) (j : Fin k) (r : Fin 4)
    (a : Key (extent m k)) :=
  Own (cell m j r) a ∨ a = .link (home gs j r) (cell m j r).val ∨ a = .gate j.val

theorem shared {gs : Fin k → Gate A (Fin m)} {j : Fin k} {r q : Fin 4}
    (diff : r ≠ q) {a} (x : accepts gs j r a) (y : accepts gs j q a) :
    a = .gate j.val := by
  have apart : cell m j r ≠ cell m j q := fun e => diff (cells e).2
  have right : home gs j r ≠ cell m j q := outside _ _ _
  have left : home gs j q ≠ cell m j r := outside _ _ _
  have addr : (cell m j r).val ≠ (cell m j q).val := fun e => apart (Fin.ext e)
  rcases x with (rfl|⟨t,rfl⟩)|rfl|rfl <;>
    simp [accepts,Own,apart,addr,right,Ne.symm left] at y ⊢

theorem related {gs : Fin k → Gate A (Fin m)} {j : Fin k} {r : Fin 4}
    {a} (x : accepts gs j r a) (y : Own (home gs j r) a) :
    a = .link (home gs j r) (cell m j r).val := by
  have diff : home gs j r ≠ cell m j r := outside _ _ _
  rcases x with (rfl|⟨t,rfl⟩)|rfl|rfl <;> simp [Own,Ne.symm diff] at y ⊢

variable (s : Signature rank) (b : Letter rank)
    {f : A → Nat} {gs : Fin k → Gate A (Fin m)} {v : Wire (extent m k) → Tree rank}

/-- A product can use the comparison between its left and result
    groups in place of a separate test against the twin. -/
structure Protocol (f : A → Nat) (gs : Fin k → Gate A (Fin m))
    (v : Wire (extent m k) → Tree rank) (u : Group m k → Tree rank) : Prop where
  atH : ∀ i j, v (h i j) = targets s b gs u i j.val
  copy : ∀ j r, r ≠ 3 → Equal v (link gs j r)
  either : ∀ j, v (y (cell m j 1) 0) = v (y (cell m j 3) 0) ∨
    v (y (cell m j 0) 0) = v (y (cell m j 2) 0)
  useY : ∀ j, v (h (cell m j 0) 0) = v (y (cell m j 1) 0)
  test : ∀ j, Equal v (compare s b f j (gs j))

theorem Check.protocol (c : Check s b f gs v) : Protocol s b f gs v (v ∘ rest) :=
  ⟨c.atH,c.copy,fun j => .inl (c.twin j),c.useY,c.test⟩

variable {w : Group m k → Word rank} {u : Group m k → Tree rank}
    (c : Protocol s b f gs v u) (read : Read s b v w)

def leading (v : Wire (extent m k) → Tree rank) (j : Fin k) (r : Fin 4) :=
  v (h (cell m j r) 0)

def selected (j : Fin k) (r : Fin 4) (a : Key (extent m k)) :=
  match a with
  | .gate _ => leading (m := m) v j r
  | _ => value s b a

include c read

theorem base_menu (d : Fin m) (t : Port (base k d)) :
    ∃ a, Own (base k d) a ∧
      v (y (base k d) t) = applyWord (w (base k d)) (value s b a) := by
  rcases read.usePort (base k d) t with g|⟨p,e⟩
  · exact ⟨_,.inl rfl,g⟩
  · rw [c.atH,basic] at e
    exact ⟨_,.inr ⟨p.val,rfl⟩,e⟩

theorem menu (j : Fin k) (r : Fin 4) (t : Port (cell m j r)) :
    ∃ a, accepts gs j r a ∧
      v (y (cell m j r) t) = applyWord (w (cell m j r)) (selected s b (v := v) j r a) := by
  rcases read.usePort (cell m j r) t with g|⟨p,e⟩
  · exact ⟨_,.inl (.inl rfl),g⟩
  by_cases zero : p.val = 0
  · rw [show p = 0 from Fin.ext zero] at e
    exact ⟨_,.inr (.inr rfl),e⟩
  rw [c.atH] at e
  by_cases one : p.val = 1
  · rw [one,secondTarget] at e
    exact ⟨_,.inr (.inl rfl),e⟩
  · rw [beyond _ _ _ _ _ _ zero one] at e
    exact ⟨_,.inl (.inr ⟨p.val,rfl⟩),e⟩

end JCA.PairWords
