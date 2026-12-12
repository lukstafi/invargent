import JCA.Designated.Games

namespace JCA.Designated
open Pattern

abbrev Witness {S : Type} (rank : S → Nat) (n : Nat) (B : Type) :=
  Fin n → Pattern rank (Var n B)

variable {S B : Type} {rank : S → Nat} {n : Nat}
    (U T : Mask n) (R : Read n B) (E : Matrix rank n B)

/-- Exactly the names read by a supplied replacement must be permitted. -/
def Permitted (w : Witness rank n B) :=
  ∀ i, T i → ∀ x, occurs x (w i) → R i x

variable [DecidablePred T]

/-- Simultaneous substitution. No witness body is itself rewritten. -/
def replace (w : Witness rank n B) : Var n B → Pattern rank (Var n B)
  | .inl i => if T i then w i else hole (.inl i)
  | .inr b => hole (.inr b)

def specialized (w : Witness rank n B) := E.map (Eqn.map (replace T w))

def With (w : Witness rank n B) :=
  Permitted T R w ∧ Valid U (specialized T E w)

def Leading := ∃ w, With U T R E w

def values (w : Witness rank n B) (G : Var n B → Pattern rank (Var n B)) :=
  fun x => (replace T w x).sub G

/-- The original game values are terms over independent input letters.
    A witness must use whole values of moves it reads. -/
def Generic (w : Witness rank n B) (G : Var n B → Pattern rank (Var n B)) :=
  Permitted T R w ∧ (leading U).Strategy G ∧ Unifies E (values T w G)

theorem with_iff (A : Alphabet rank) (w : Witness rank n B) :
    With U T R E w ↔ ∃ G, Generic U T R E w G := by
  rw [With,← leading_iff,Information.generic A]
  simp only [specialized,unifies_map,Generic,values]
  exact ⟨fun ⟨h,G,s,u⟩ => ⟨G,h,s,u⟩,fun ⟨G,h,s,u⟩ => ⟨h,G,s,u⟩⟩

theorem leading_generic (A : Alphabet rank) :
    Leading U T R E ↔ ∃ w G, Generic U T R E w G := by
  simp only [Leading,with_iff U T R E A]

theorem valid_holds (w : Witness rank n B)
    (t : Var n B → Tree rank) :
    Holds (specialized T E w) t ↔ Holds E (fun x => (replace T w x).eval t) :=
  holds_map ..

theorem free_inputs (base : Tree rank) (ok : Leading U T R E) :
    ∀ b : B → Tree rank, ∃ g, Holds E (Sum.elim g b) := by
  obtain ⟨w,_,v⟩ := ok
  intro b
  obtain ⟨play,_,win⟩ := v b
  let t := Sum.elim (play (fun _ => base)) b
  let g := fun i => (replace T w (.inl i)).eval t
  refine ⟨g,?_⟩
  have eq : Sum.elim g b = fun x => (replace T w x).eval t := by
    funext x; cases x <;> rfl
  rw [eq]
  exact (valid_holds T E w _).mp (win _)

theorem monotone {R' : Read n B} (more : ∀ i, T i → ∀ x, R i x → R' i x)
    (ok : Leading U T R E) : Leading U T R' E := by
  obtain ⟨w,allowed,h⟩ := ok
  exact ⟨w,fun i hi x occ => more i hi x (allowed i hi x occ),h⟩

end JCA.Designated
