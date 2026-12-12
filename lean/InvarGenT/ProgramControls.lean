import InvarGenT.Controls
import InvarGenT.Program

namespace InvarGenT.Controls
open Formula

def box : Ctor where
  arity := 1
  Public := Unit
  Hidden := Bool
  result _ := .data 1 [] []
  datatype _ := ⟨1, [], [], rfl⟩
  guard _ _ := True
  field _ b _ := if b then .bool else .int 0

def boxed : Scheme := fun t => t = .data 1 [] []
def expose := Pat.ctor box (fun _ => .bind 7)

/-- Both fields can actually occur. Choosing the hidden type existentially
    at publication would admit an export of Bool. -/
theorem cannot_export_hidden :
    (∃ Δ, expose.Binds (.data 1 [] []) Δ ∧ Δ.lookup 7 = some .bool) ∧
    ¬ (publicationGoal expose boxed 7 (fun u => u = .bool)).Holds := by
  constructor
  · exact ⟨_, .ctor (k := box) () true (fun _ => [(7, .bool)]) trivial
      (fun _ => .bind _ _), rfl⟩
  · rw [publication_iff]
    intro h
    obtain ⟨t, ht, every⟩ := h.2 .bool rfl
    change t = _ at ht
    subst t
    have impossible : some (Ty.int 0) = some Ty.bool :=
      every _ (.ctor (k := box) () false (fun _ => [(7, .int 0)]) trivial
        (fun _ => .bind _ _))
    cases impossible

def identityItem (tests : List Expr) :=
  Item.recursive 1 identityScheme identityFn tests

def useIdentity : Item :=
  .define (.bind 2) (fun t => t = .int 4)
    (.app (.var 1) (.lit 4)) [(2, fun t => t = .int 4)]

theorem accepted_identity :
    Checked Valid plain empty [identityItem [], useIdentity] := by
  simp only [Checked, ideal_iff, identityItem, useIdentity, Item.goal, Holds, holds_conjoin,
    Item.extend, publication_iff, variable_publication, Pat.down]
  simp [identityFn, identityScheme, single, Expr.RecValue, gen, clauseGoal,
    Pat.up, Facts, Env.push, Env.extend, empty, Generalizable, Monomorphic, plain,
    variable_publication]
  left
  refine ⟨fun a => ⟨a, a, ⟨rfl,rfl⟩, .bind _ _, Fin.elim0, ?_, Fin.elim0, ?_, fun _ => rfl⟩,
    .arr .bool .bool, .bool, rfl⟩ <;> exact fun i => Fin.elim0 i

theorem rejected_test (check : Prop → Formula → Prop) (trust : Reliable check) :
    ¬ Checked check plain empty [identityItem [.reject]] := by
  intro ok
  cases checked_programs_are_typable trust ok with
  | cons good _ =>
    cases good with
    | recursive _ _ _ tests => cases tests .reject (by simp)

end InvarGenT.Controls
