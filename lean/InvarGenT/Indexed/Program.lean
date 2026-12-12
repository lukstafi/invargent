import InvarGenT.Indexed.Generate
import InvarGenT.Reduction
import InvarGenT.Loading

namespace InvarGenT.Indexed
open Symbolic SortModel

theorem uniform {labels : List Nat} {G : Globals} {c : Bool} {Γ : Locals}
    {e : Code} {t : TypeExpr} {ps : List Atom} {solve : Solver} {n : Nat}
    (trust : Trusted solve) (ok : run solve n (require ps (e.gen labels G c Γ t))) :
    Context.Under (invariant labels) (fun ρ => allHold ρ ps) c
      (fun ρ => env G ρ Γ) e.erase (fun ρ => t.eval ρ) := by
  apply Context.Under.iff.mpr
  intro ρ h
  apply (gen_iff ..).mpr
  exact Code.generated ((require_iff ..).mp (checked trust ok ρ) h)

/-- An explicit integer valuation is enough to witness that a scheme
    is inhabited. Unspecified coordinates default to zero. -/
abbrev Seed := List (Name × Int)

def seed (s : Seed) : Val := fun x => (s.lookup x).getD 0

def inhabited (s : Schema) (z : Seed) :=
  s.guard.all (fun a => match a with
    | .eq l r => val (seed z) l == val (seed z) r
    | .le l r => decide (val (seed z) l ≤ val (seed z) r))

theorem inhabited_ok {s : Schema} {z : Seed} (ok : inhabited s z) : ∃ t, s.denotes t := by
  refine ⟨s.type.eval (seed z),seed z,?_,rfl⟩
  intro a m
  have h := List.all_eq_true.mp ok a m
  cases a with
  | eq => exact eq_of_beq h
  | le l r =>
    change val (seed z) l ≤ val (seed z) r
    exact of_decide_eq_true h

structure Definition where
  name : Name
  schema : Schema
  seed : Seed
  body : Code

namespace Definition
variable (d : Definition)

def recursive : Code → Bool
  | .abs .. => true
  | _ => false

def extend (G : Globals) := (d.name,d.schema)::G

def erase : Item := .recursive d.name d.schema.denotes d.body.erase []

def obligation (labels : List Nat) (G : Globals) :=
  require d.schema.guard (d.body.gen labels (d.extend G) true [] d.schema.type)

def check (solve : Solver) (n : Nat) (labels : List Nat) (G : Globals) :=
  recursive d.body && inhabited d.schema d.seed && run solve n (d.obligation labels G)

theorem extend_eq (G : Globals) :
    global (d.extend G) = d.erase.extend (global G) := global_cons ..

theorem sound {solve : Solver} {n : Nat} {labels : List Nat} {G : Globals}
    (trust : Trusted solve) (ok : d.check solve n labels G) :
    Item.OK (invariant labels) (global G) d.erase := by
  obtain ⟨tests,pass⟩ := (Bool.and_eq_true ..).mp ok
  obtain ⟨abs,sat⟩ := (Bool.and_eq_true ..).mp tests
  refine .recursive ?_ (inhabited_ok sat) ?_ (by simp)
  · cases h : d.body <;> rw [h] at abs <;> first | contradiction | trivial
  · rintro t ⟨ρ,guard,rfl⟩
    have typing := Code.generated ((require_iff ..).mp (checked trust pass ρ) guard)
    rw [← global_cons]
    exact typing

end Definition

def verify (solve : Solver) (n : Nat) (labels : List Nat) (G : Globals) : List Definition → Bool
  | [] => true
  | d :: ds => d.check solve n labels G && verify solve n labels (d.extend G) ds

theorem verified {solve : Solver} {n : Nat} {labels : List Nat} {G : Globals}
    {ds : List Definition} (trust : Trusted solve) (ok : verify solve n labels G ds) :
    WellTyped (invariant labels) (global G) (ds.map Definition.erase) := by
  induction ds generalizing G with
  | nil => exact .nil _
  | cons d ds ih =>
    obtain ⟨first,rest⟩ := (Bool.and_eq_true ..).mp ok
    refine .cons (d.sound trust first) ?_
    rw [← d.extend_eq]; exact ih rest

end InvarGenT.Indexed
