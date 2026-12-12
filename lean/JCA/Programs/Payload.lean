import JCA.Answers

namespace JCA.Programs.Payload
open Pattern

inductive Coord
  | h
  | k
  | y

variable {S H B : Type} {r : S → Nat}
abbrev Triple (r : S → Nat) := Coord → Tree r

def triple (a b c : Tree r) : Triple r
  | .h => a
  | .k => b
  | .y => c

/-- Returning the field of Left requires y = k whenever h = A.
    Returning the field of Right requires y = h whenever k = A. -/
def Safe (a : Tree r) (v : Triple r) :=
  (v .h = a → v .y = v .k) ∧ (v .k = a → v .y = v .h)

def Sound (a : Tree r) (R : Relation r Coord) := ∀ v, R v → Safe a v

def left (a : Tree r) : Coord → Pattern r Unit
  | .h => lift a
  | .k | .y => hole ()

def right (a : Tree r) : Coord → Pattern r Unit
  | .k => lift a
  | .h | .y => hole ()

theorem left_inst (a t : Tree r) : inst (left a) (triple a t t) :=
  ⟨fun _ => t,by rintro (_|_|_) <;> simp [left,triple,eval]⟩

theorem right_inst (a t : Tree r) : inst (right a) (triple t a t) :=
  ⟨fun _ => t,by rintro (_|_|_) <;> simp [right,triple,eval]⟩

theorem left_sound (a : Tree r) : Sound a (inst (left a)) := by
  rintro v ⟨θ,eq⟩
  rw [funext eq]
  simp [Safe,left,eval]

theorem right_sound (a : Tree r) : Sound a (inst (right a)) := by
  rintro v ⟨θ,eq⟩
  rw [funext eq]
  simp [Safe,right,eval]

/-- The four-corner obstruction, with no arity restriction on the two
    different ground roots. -/
theorem fourth {P : Coord → Pattern r H} {a b : Tree r}
    (different : ∀ g args args', a = .node g args → b ≠ .node g args')
    (aa : inst P (triple a a a)) (ab : inst P (triple a b b))
    (ba : inst P (triple b a b)) : inst P (triple a a b) := by
  classical
  obtain ⟨ρ,e⟩ := aa
  obtain ⟨σ,f⟩ := ab
  obtain ⟨τ,k⟩ := ba
  cases eq : P .y with
  | node g args =>
    have ae := e .y
    have be := f .y
    rw [eq,eval] at ae be
    exact (different g _ _ ae be).elim
  | hole u =>
    have aρ : ρ u = a := by simpa [eq,eval,triple] using (e .y).symm
    have bσ : σ u = b := by simpa [eq,eval,triple] using (f .y).symm
    have bτ : τ u = b := by simpa [eq,eval,triple] using (k .y).symm
    have ne : a ≠ b := by
      rintro rfl
      cases a with
      | node g args => exact different _ _ _ rfl rfl
    have noH (h : occurs u (P .h)) : False :=
      ne (aρ.symm.trans ((recover h ((e .h).symm.trans (f .h))).trans bσ))
    have noK (h : occurs u (P .k)) : False :=
      ne (aρ.symm.trans ((recover h ((e .k).symm.trans (k .k))).trans bτ))
    let θ := fun x => if x = u then b else ρ x
    have unchanged {t : Pattern r H} (no : ¬ occurs u t) : t.eval ρ = t.eval θ :=
      congr_eval _ (fun x hx => (if_neg (show x ≠ u from fun he => no (he ▸ hx))).symm)
    refine ⟨θ,?_⟩
    rintro (_|_|_)
    · exact (e .h).trans (unchanged noH)
    · exact (e .k).trans (unchanged noK)
    · simp [eq,triple,eval,θ]

theorem no_principal (A : Alphabet r) (a : Tree r) {P : Coord → Pattern r H}
    (sound : Sound a (inst P)) (l : ∀ v, inst (left a) v → inst P v)
    (rgt : ∀ v, inst (right a) v → inst P v) : False := by
  cases a with
  | node g args =>
    obtain ⟨b,diff⟩ := A.avoid g
    let a : Tree r := .node g args
    have neq (f xs ys) (e : a = .node f xs) : b ≠ .node f ys := by
      have h := (Tree.node.inj e).1
      subst f; exact diff ys
    have bad := fourth neq (l _ (left_inst a a)) (l _ (left_inst a b))
      (rgt _ (right_inst a b))
    exact diff args ((sound _ bad).1 rfl)

/-- FSCD prop:payload for arbitrary conjunctions of equations, allowing
    additional variables and projection. -/
theorem no_principal_equations (A : Alphabet r) (a : Tree r)
    (E : Constraint r (Coord ⊕ B)) (sound : Sound a (projects E))
    (l : ∀ v, inst (left a) v → projects E v)
    (rgt : ∀ v, inst (right a) v → projects E v) : False := by
  obtain ⟨P,pres⟩ := presents_of_sat (l _ (left_inst a a))
  rw [pres.eq] at sound l rgt
  exact no_principal A a sound l rgt

end JCA.Programs.Payload
