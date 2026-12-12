import InvarGenT.Lattice.Capture
import InvarGenT.Lattice.Models

namespace InvarGenT.Lattice.Binary
open Symbolic SortModel

abbrev p := discrete 4

/-- A has three points. Each other generator covers one point of A
    and has a private point. -/
def sets : Nat → BitVec 6
  | 0 => 0b000111
  | 1 => 0b001001
  | 2 => 0b010010
  | _ => 0b100100

def exampleModel : Model p where
  d := power 5
  g := sets
  order i _ j _ h := by
    change (i == j) = true at h
    rw [eq_of_beq h]
    apply DL.refl

theorem binary : exampleModel.Binary := by
  unfold Model.Binary
  change (∀ i : Fin 4, ¬ (sets i ||| 0 = 0)) ∧
    (∀ i j : Fin 4, sets i ||| sets j = sets j → (i.val == j.val) = true) ∧
    (∀ i j l : Fin 4, sets i ||| (sets j ||| sets l) = (sets j ||| sets l) →
      (i.val == j.val) = true ∨ (i.val == l.val) = true)
  decide

def coveredByThree (a : Model p) :=
  a.d.le (a.g 0) (a.d.join (a.g 1) (a.d.join (a.g 2) (a.g 3)))

theorem covered : coveredByThree exampleModel := by
  change subset (sets 0) (sets 1 ||| (sets 2 ||| sets 3))
  rfl

theorem no_finite {a : Model p} (n : a.Negative) : ¬coveredByThree a := by
  intro yes
  have unit : a.d.join (a.g 3) a.d.bot = a.g 3 :=
    a.d.antisymm ((a.d.upper ..).mpr ⟨a.d.refl _,a.d.least _⟩) (a.d.joinL ..)
  have hit := n 0 (by decide) [1,2,3] (by simp [p,discrete]) (by
    simp only [DL.sup,unit]; exact yes)
  simp [p,discrete] at hit

theorem gap : exampleModel.Binary ∧ ¬ exampleModel.Negative :=
  ⟨binary,fun h => no_finite h covered⟩

def obligation : p.Formula :=
  .satEx [] (p.leq (.const 0) (p.join (.const 1) (p.join (.const 2) (.const 3))))

theorem refuted : ¬∀ w ρ, obligation.Holds w ρ := by
  intro ok
  obtain ⟨w,_,h⟩ := ok p.empty p.model.language.base
  exact no_finite (p.negative w) h

theorem rejected : p.accept obligation = false :=
  Bool.eq_false_iff.mpr fun h => refuted (p.valid h)

end InvarGenT.Lattice.Binary
