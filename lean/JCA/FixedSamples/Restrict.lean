import JCA.FixedSamples.Trace
import JCA.FixedSamples.Solve

namespace JCA.FixedSamples
open DAG Programs

variable {A V S : Type} {m : Nat} [DecidableEq A] [DecidableEq V] [DecidableEq S]

def keep (x : A) (v : V) (p : A × V) := decide (x = p.1 → v = p.2)

def restrict (ok : A → V → Bool) (r : Trace A V) (x : A) (v : V) :=
  ok x v && r.all (keep x v)

theorem restrict_iff (ok : A → V → Bool) (r : Trace A V) (f : A → V) :
    (∀ x, restrict ok r x (f x)) ↔ (∀ x, ok x (f x)) ∧ Fits f r := by
  simp only [restrict,Bool.and_eq_true,List.all_eq_true,keep,decide_eq_true_eq]
  constructor
  · intro good
    exact ⟨fun x => (good x).1,fun p mem => (good p.1).2 p mem rfl⟩
  · rintro ⟨good,hit⟩ x
    exact ⟨good x,fun p mem eq => by rw [eq]; exact hit p mem⟩

attribute [local instance] tupleEq
variable (xs : Roster A) (ss : Roster S) (vs : Space (Column S m))
    (D C : Links A) (ok : A → Column S m → Bool)

def ask (r : Trace A (Column S m)) : Bool :=
  (tables xs vs (partition D) (partition (D++C)) (restrict ok r)).any (test (space ss) vs)

theorem decisions [Nonempty S] :
    Decides (ask xs ss (palette ss m) D C ok) (Feasible D C ok) := by
  intro r
  change decideColumns xs ss D C (restrict ok r) ↔ _
  rw [decide_iff]
  apply exists_congr
  intro f
  rw [Feasible,Feasible,restrict_iff]
  exact ⟨fun ⟨⟨p,q⟩,h⟩ => ⟨⟨p,h⟩,q⟩,fun ⟨⟨p,h⟩,q⟩ => ⟨⟨p,q⟩,h⟩⟩

theorem ask_nil : ask xs ss (palette ss m) D C ok [] = decideColumns xs ss D C ok := by
  have eq : restrict ok [] = ok := by funext x v; simp [restrict]
  rw [ask,eq]
  rfl

def reconstruct (a : S) : A → Column S m :=
  let fallback := diagonal a
  lookup fallback (fill vs fallback (ask xs ss vs D C ok) xs.items [])

theorem reconstructed (a : S) (yes : decideColumns xs ss D C ok) :
    Feasible D C ok (reconstruct xs ss (palette ss m) D C ok a) := by
  have : Nonempty S := ⟨a⟩
  exact recover _ _ _ (decisions xs ss D C ok) xs.complete
    (by rw [ask_nil]; exact yes)

end JCA.FixedSamples
