import JCA.PurePin.Position

namespace JCA.PurePin
open Pattern Partition LinearExamples
open GroundPin renaming Alphabet → Kit
variable {S H : Type} {rank : S → Nat}

namespace Blocks
open Port
variable {R : Instance} {s : Port R → Nat}

structure Good (s : Port R → Nat) : Prop where
  d : Equal (D R) s
  c : Equal (C R) s
  force : Forces (D R) (C R) (label (h R) s)

def point (s : Port R → Nat) (i : R.Input) := s hub + atPort R i

def graph (s : Port R → Nat) : Edges Nat :=
  (D R).map fun e => (label (h R) s e.1,label (h R) s e.2)

def targets (s : Port R → Nat) := R.inputs.map (point s)

def Inside (s : Port R → Nat) (x : Nat) := x = s hub ∨ ∃ i, x = point s i

namespace Good
variable (ok : Good s)
include ok

theorem spans : Spans (graph s) (s hub) (targets s) := by
  intro p stable x m
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
  have eq := (conclusion R _).mp (ok.force p ((equal_map _ _ _).mp stable)) i
  simp only [Function.comp_apply,label,h,Nat.zero_add,← (conclusion R _).mp ok.c i] at eq
  rw [point,Nat.add_comm]
  exact eq.symm

theorem inside {a b : Port R} (mem : (a,b) ∈ D R) :
    Inside s (label (h R) s a) ∧ Inside s (label (h R) s b) := by
  have nd : (targets s).Nodup :=
    nd_map (slots_nd _) (fun _ _ e => injective R (Nat.add_left_cancel e))
  have no : s hub ∉ targets s := by
    intro m
    obtain ⟨i,_,e⟩ := List.mem_map.mp m
    have := positive R i
    unfold point at e
    omega
  have len : (graph s).length ≤ (targets s).length := by
    simp only [graph,targets,List.length_map,(size R).2.1,R.counts.1,Nat.le_refl]
  have part (x : Nat) (h : x = s hub ∨ x ∈ targets s) : Inside s x := by
    rcases h with e | m
    · exact Or.inl e
    obtain ⟨i,_,e⟩ := List.mem_map.mp m
    exact Or.inr ⟨i,e.symm⟩
  have r := ok.spans.tight nd no len
    (e := (label (h R) s a,label (h R) s b)) (List.mem_map.mpr ⟨_,mem,rfl⟩)
  exact ⟨part _ r.1,part _ r.2⟩

theorem bridge_inside (j : R.Group) :
    Inside s (s (left j)) ∧ Inside s (start R j + s (left j)) := by
  have r := ok.inside (a := left j) (b := right j)
    (List.mem_append_left _ (List.mem_map.mpr ⟨j,mem_names _,rfl⟩))
  simpa only [label,h,Nat.zero_add,← ((premise R _).mp ok.d).1 j] using r

theorem item_inside (t : R.Token) :
    Inside s (s (center t.row)) ∧ Inside s (t.pos.val + 1 + s (center t.row)) := by
  have r := ok.inside (a := center t.row) (b := tip t)
    (List.mem_append_right _ (List.mem_map.mpr ⟨t,mem_slots _,rfl⟩))
  simpa only [label,h,Nat.zero_add,← ((premise R _).mp ok.d).2 t] using r

end Good
end Blocks

end JCA.PurePin
