import JCA.PurePin.Finite
import JCA.Monadic.Components

namespace JCA.PurePin
open Pattern Partition LinearExamples
open GroundPin renaming Alphabet → Kit
variable {S H : Type} {rank : S → Nat}

open Monadic (classes classes_ok sameClass)
variable {X : Type} (D C : Edges X) (f : X → Nat)

def endpoints := D.map (fun e => (f e.1,f e.2))

theorem test : Forces D C f ↔ Equal C (classes (endpoints D f) ∘ f) := by
  have pre : Equal D (classes (endpoints D f) ∘ f) := by
    intro e m
    exact classes_ok (endpoints D f) (f e.1,f e.2) (List.mem_map.mpr ⟨_,m,rfl⟩)
  constructor
  · exact fun h => h.extend _ pre
  · intro eq p stable e m
    apply sameClass (es := endpoints D f) _ (eq e m)
    exact (equal_map D f p).mpr stable

def equal (D : Edges X) (v : X → Nat) :=
  D.all fun e => decide (v e.1 = v e.2)

theorem equal_iff : equal D f = true ↔ Equal D f := by
  simp [equal,List.all_eq_true,Equal]

def connected :=
  let rep := classes (endpoints D f)
  equal C (rep ∘ f)

theorem connected_iff : connected D C f = true ↔ Forces D C f :=
  (equal_iff _ _).trans (test _ _ _).symm

def check (h s : X → Nat) :=
  equal D s && equal C s && connected D C (label h s)

theorem check_iff (h s : X → Nat) : check D C h s = true ↔
    Equal D s ∧ Equal C s ∧ Forces D C (label h s) := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true,equal_iff,equal_iff,connected_iff,and_assoc]

theorem check_sound (h s : X → Nat) (yes : check D C h s = true) (A : Kit rank)
    {xs : List X} (all : ∀ x, x ∈ xs) : Answer A D C h (plan A h s) := by
  obtain ⟨d,c,force⟩ := (check_iff _ _ _ _).mp yes
  exact ⟨fun _ => ⟨low A all h d,relevance A d c force⟩,high A h s⟩

end JCA.PurePin
