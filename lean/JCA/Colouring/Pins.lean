import JCA.Colouring.Palette

/- FSCD prop:colouring (1). The only premise is y = z. -/
namespace JCA.Colouring.Pins
open Pattern

variable {S : Type} {rank : S → Nat} {n m : Nat}

abbrev Idx (n m : Nat) := Fin (m + 2 + n)
abbrev Terms (rank : S → Nat) (n m : Nat) := Bodies rank (m + 2 + n)
abbrev Env (rank : S → Nat) (n m : Nat) := Val rank (m + 2 + n)

def h (n : Nat) (e : Fin m) : Idx n m := ⟨e.val,by omega⟩
def y (n m : Nat) : Idx n m := ⟨m,by omega⟩
def z (n m : Nat) : Idx n m := ⟨m+1,by omega⟩
def x (m : Nat) (v : Fin n) : Idx n m := ⟨m+2+v.val,by omega⟩

def U (n m : Nat) (i : Idx n m) : Prop := i.val < m
def D (rank : S → Nat) (n m : Nat) : Constraint rank (Idx n m) :=
  [⟨hole (y n m), hole (z n m)⟩]

variable (K : Kit rank) (G : Graph n m)

def C : Constraint rank (Idx n m) :=
  ⟨hole (y n m),lift (K.page m)⟩ ::
    (indices m).map fun e =>
      ⟨hole (h n e), K.pair (lift K.tag) (K.pair (hole (x m (G.src e))) (hole (x m (G.dst e))))⟩

theorem shape : (D rank n m).length = 1 ∧ (C K G).length = m + 1 := by simp [D,C]

theorem pre (g : Env rank n m) : Holds (D rank n m) g ↔ g (y n m) = g (z n m) := by
  simp [Holds,D,eval]

theorem post (g : Env rank n m) : Holds (C K G) g ↔ g (y n m) = K.page m ∧
    ∀ e, g (h n e) = K.pin (g (x m (G.src e))) (g (x m (G.dst e))) := by
  simp [Holds,C,eval,Kit.pin]

def Answer (K : Kit rank) (G : Graph n m) := One (U n m) (D rank n m) (C K G)

theorem copied {B : Terms rank n m} (scope : Strategy (U n m) B)
    (θ : Env rank n m) (e : Fin m) : read B θ (h n e) = θ (h n e) := by
  unfold read
  rw [scope.1 (h n e) e.isLt,eval]

/-- If neither body reads an input, changing that input to the atom
    leaves the premise true and breaks the corresponding conclusion. -/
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
    rw [pre,same _ (fun occ => absent (.inl occ)),same _ (fun occ => absent (.inr occ))]
    exact (pre _).mp active
  have edge := ((post K G _).mp (relevant ρ ok)).2 e
  rw [copied scope] at edge
  have atom : ρ (h n e) = K.atom := if_pos rfl
  rw [atom] at edge
  exact K.atom_ne _ _ edge

theorem sound (ans : Answer K G) : G.Colourable := by
  obtain ⟨B,scope,⟨θ,active⟩,relevant⟩ := (one_iff K.alphabet _ _ _).mp ans
  obtain ⟨page,edge⟩ := (post K G _).mp (relevant θ active)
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

end JCA.Colouring.Pins
