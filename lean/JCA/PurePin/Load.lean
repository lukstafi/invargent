import JCA.PurePin.Local

namespace JCA.PurePin
open Pattern Partition LinearExamples
open GroundPin renaming Alphabet → Kit
variable {S H : Type} {rank : S → Nat}

namespace Blocks
open Port
variable {R : Instance} {s : Port R → Nat}
    (v : R.Item → R.Input) (j : R.Group)

def localEdges (s : Port R → Nat) :=
  (R.bucket (fun i => (v i).row) j).map fun t =>
    (s (center t.row),t.pos.val + 1 + s (center t.row))

theorem Good.local_span (ok : Good s) (promise : R.Three)
    (centers : ∀ i, s (center i) = point s (v i)) :
    Spans (localEdges v j s) (origin s j) (interior s j) := by
  intro p stable y my
  let q := restrict s j p
  have all : Equal (D R) (q ∘ label (h R) s) := by
    apply (premise R _).mpr
    obtain ⟨left,right⟩ := (premise R _).mp ok.d
    constructor
    · intro k
      simp only [Function.comp_apply,label,h,Nat.zero_add,← left k,ok.bridges]
      rw [Nat.add_comm]
      exact (if_neg (hub_out s j)).trans (if_neg (outside s j k)).symm
    · intro t
      simp only [Function.comp_apply,label,h,Nat.zero_add,← right t]
      obtain ⟨w,group,e⟩ := ok.tip_at promise (t := t) (centers t.row)
      by_cases hit : (v t.row).row = j
      · have edge : p (s (center t.row)) = p (t.pos.val + 1 + s (center t.row)) :=
          stable _ (List.mem_map.mpr ⟨t,(R.mem_bucket _ _ _).mpr hit,rfl⟩)
        rw [e,centers] at edge ⊢
        unfold q
        rw [Blocks.inside s j p hit,Blocks.inside s j p (group.trans hit),edge]
      · rw [e,centers]
        exact (if_neg (group_only s j hit)).trans
          (if_neg (group_only s j (fun eq => hit (group.symm.trans eq)))).symm
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp my
  let u : R.Input := ⟨j,k.succ⟩
  have eq := (conclusion R _).mp (ok.force q all) u
  simp only [Function.comp_apply,label,h,Nat.zero_add,← (conclusion R _).mp ok.c u] at eq
  rw [Nat.add_comm (atPort R u)] at eq
  change q (s hub) = q (point s u) at eq
  unfold q at eq
  rw [Blocks.inside s j p (u := u) rfl,restrict,if_neg (hub_out s j)] at eq
  rw [show origin s j + k.val + 1 = point s u from by
    change s hub + start R j + k.val + 1 = s hub + (start R j + (k.val+1))
    omega]
  exact eq.symm

end Blocks

end JCA.PurePin
