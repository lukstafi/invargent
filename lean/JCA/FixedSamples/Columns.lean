import JCA.FixedSamples.Leaves

namespace JCA.FixedSamples
open Pattern Constants

variable {S X : Type} {rank : S → Nat} {m : Nat}

/-- One active value followed by a value from each sample completion. -/
abbrev Column (S : Type) (m : Nat) := S × (Fin m → S)

def diagonal (s : S) : Column S m := (s,fun _ => s)

def Fixes (f : Column S m → S) := ∀ s, f (diagonal s) = s

def low : Column S m → S := Prod.fst
def high (i : Fin m) : Column S m → S := fun c => c.2 i

theorem low_fixes : Fixes (low (m := m) (S := S)) := fun _ => rfl
theorem high_fixes (i : Fin m) : Fixes (high (S := S) i) := fun _ => rfl

def collect (x : X → Tree rank) (ys : Fin m → X → Tree rank) (i : X) : Column S m :=
  (label (x i),fun j => label (ys j i))

def generate (only : ∀ s, rank s = 0) (c : X → Column S m) (f : Column S m → S) :=
  fun i => atom (f (c i)) (only _)

theorem generate_low (only : ∀ s, rank s = 0)
    (x : X → Tree rank) (ys : Fin m → X → Tree rank) :
    generate only (collect x ys) low = x := funext fun _ => reify only _

theorem generate_high (only : ∀ s, rank s = 0)
    (x : X → Tree rank) (ys : Fin m → X → Tree rank) (i : Fin m) :
    generate only (collect x ys) (high i) = ys i := funext fun _ => reify only _

theorem map_eval (only : ∀ s, rank s = 0)
    (x : X → Tree rank) (ys : Fin m → X → Tree rank)
    {f : Column S m → S} (fixed : Fixes f) (p : Pattern rank X) :
    label (eval (generate only (collect x ys) f) p) =
      f (label (p.eval x),fun i => label (p.eval (ys i))) := by
  cases p with
  | hole => rfl
  | node s _ => exact (fixed s).symm

/-- Coordinatewise application of any operation fixing constant columns
    preserves a conjunction of leaf equalities. -/
theorem map_holds (only : ∀ s, rank s = 0) {E : Constraint rank X}
    {x : X → Tree rank} {ys : Fin m → X → Tree rank}
    (active : Holds E x) (sample : ∀ i, Holds E (ys i))
    {f : Column S m → S} (fixed : Fixes f) :
    Holds E (generate only (collect x ys) f) := by
  intro e mem
  rw [← label_eq only,map_eval only _ _ fixed,map_eval only _ _ fixed,active e mem]
  exact congrArg f (Prod.ext rfl (funext fun i => congrArg label (sample i e mem)))

theorem map_projects (only : ∀ s, rank s = 0) {B : Type}
    {E : Constraint rank (X ⊕ B)} {x : X → Tree rank} {ys : Fin m → X → Tree rank}
    (active : projects E x) (sample : ∀ i, projects E (ys i))
    {f : Column S m → S} (fixed : Fixes f) :
    projects E (generate only (collect x ys) f) := by
  obtain ⟨b,hb⟩ := active
  obtain ⟨bs,ok⟩ := Classical.skolem.mp sample
  refine ⟨generate only (collect b bs) f,?_⟩
  have good := map_holds only hb ok fixed
  have eq : generate only (collect (Sum.elim x b) (fun j => Sum.elim (ys j) (bs j))) f =
      Sum.elim (generate only (collect x ys) f) (generate only (collect b bs) f) := by
    funext i
    cases i <;> rfl
  rwa [eq] at good

end JCA.FixedSamples
