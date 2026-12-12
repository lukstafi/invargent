import InvarGenT.Progress.Job

namespace InvarGenT.Progress.Automatic
open Indexed Screen

/-- Erasure retains the field count of a constructor even when its
    result or guard is an opaque Lean function. -/
def distinct (ds : List Decl) :=
  ds.all fun a => ds.all fun b => a.arity != b.arity || same a b

def Separates (s : Scope) :=
  ∀ {a b : Ctor}, s.ctor a → s.ctor b → a.arity = b.arity → a = b

def scope (ds : List Decl) : Scope := ⟨declared ds,fun _ => True⟩

theorem separates {ds} (ok : distinct ds) : Separates (scope ds) := by
  rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩ eq
  have h := List.all_eq_true.mp (List.all_eq_true.mp ok a ha) b hb
  change a.arity = b.arity at eq
  have yes := ((Bool.or_eq_true ..).mp h).resolve_left (by simp [eq])
  exact congrArg Decl.ctor ((same_iff ..).mp yes)

def pat : Pat → Pat → Bool
  | .wild, .wild => true
  | .bind x, .bind y => x == y
  | .both p q, .both p' q' => pat p p' && pat q q'
  | .ctor k args, .ctor j rest =>
    if h : k.arity = j.arity then everyArm fun i => pat (args i) (rest (Fin.cast h i))
    else false
  | _, _ => false

theorem pat_self (p : Pat) : pat p p := by
  induction p with
  | wild => rfl
  | bind => simp [pat]
  | both _ _ l r => simp [pat,l,r]
  | ctor k args ih => simpa [pat,every_iff] using ih

theorem pat_eq {s : Scope} (sep : Separates s)
    {p q} (hp : s.pattern p) (hq : s.pattern q) (ok : pat p q) : p = q := by
  induction p generalizing q with
  | wild => cases q <;> first | rfl | contradiction
  | bind x =>
    cases q <;> try contradiction
    rw [pat] at ok
    rw [beq_iff_eq.mp ok]
  | both p r' l r =>
    cases q <;> try contradiction
    obtain ⟨a,b⟩ := (Bool.and_eq_true ..).mp ok
    rw [l hp.1 hq.1 a,r hp.2 hq.2 b]
  | ctor k args ih =>
    cases q <;> try contradiction
    rw [pat] at ok
    split at ok
    · rename_i j fields eq
      have same := sep hp.1 hq.1 eq
      subst j
      exact congrArg (Pat.ctor k) (funext fun i => ih i (hp.2 i) (hq.2 i) (every_iff.mp ok i))
    · contradiction

end InvarGenT.Progress.Automatic
