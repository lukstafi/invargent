import JCA.PurePin.Load

namespace JCA.PurePin
open Pattern Partition LinearExamples
open GroundPin renaming Alphabet → Kit
variable {S H : Type} {rank : S → Nat}

namespace Blocks
open Port
variable {R : Instance} {A : Kit rank}

theorem reverse (promise : R.Three) (yes : question R A) : R.Feasible := by
  obtain ⟨s,d,c,force⟩ := (criterion A (all R)).mp yes
  have ok : Good s := ⟨d,c,force⟩
  obtain ⟨v,centers⟩ := Classical.skolem.mp (ok.center_at promise)
  refine ⟨fun i => (v i).row,R.saturate _ (fun j => ?_)⟩
  have bound := (ok.local_span v j promise centers).count (interior_nd s j) (outside s j j)
  simpa only [interior,List.length_map,names_size,localEdges,R.bucket_size] using bound

/-- One variable-only implication and one ground tuple. Premise and
    conclusion have disjoint variables and equal numbers of equations. -/
theorem reduction (A : Kit rank) (promise : R.Three) :
    Plain (terms rank (D R)) (terms rank (C R)) [sample A (h R)] ↔ R.Triples := by
  rw [promise.iff_feasible]
  exact ⟨reverse promise,forward A⟩

theorem no_symbols (rank : S → Nat) {e}
    (mem : e ∈ terms rank (D R) ∨ e ∈ terms rank (C R)) :
    ∃ x y, e = ⟨hole x,hole y⟩ := by
  rcases mem with m|m <;> obtain ⟨_,_,rfl⟩ := List.mem_map.mp m <;> exact ⟨_,_,rfl⟩

def output : Port R → Bool
  | hub | target _ => true
  | _ => false

theorem disjoint {e a} (pre : e ∈ D R) (post : a ∈ C R) :
    output e.1 = false ∧ output e.2 = false ∧ output a.1 = true ∧ output a.2 = true := by
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp post
  rcases List.mem_append.mp pre with m|m <;>
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp m <;> exact ⟨rfl,rfl,rfl,rfl⟩

end Blocks

end JCA.PurePin
