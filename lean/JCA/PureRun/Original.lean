import JCA.PureRun.Written
import JCA.PurePin.Size

namespace JCA.PureRun
open PurePin.Blocks (Port h ports)
open PurePin.Blocks.Port
open Partition (Instance row names)
open GroundPin (sum_append)
open GroundPin renaming Alphabet → Kit
open LinearExamples
variable {S : Type} {rank : S → Nat} (R : Instance) (f : Port R → Nat)

private theorem item_row (i : R.Item) :
    (row (fun j => R.weight j + 1) i).map (f ∘ item R) =
      f (center i) :: (row R.weight i).map (f ∘ tip) := by
  simp only [row,names,List.map_map,Binary.map_ofFn]
  rw [List.ofFn_succ]
  rfl

private theorem item_sum (xs : List R.Item) :
    ((xs.flatMap (row (fun i => R.weight i + 1))).map (f ∘ item R)).sum =
    (xs.map (f ∘ center)).sum + ((xs.flatMap (row R.weight)).map (f ∘ tip)).sum := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [List.flatMap_cons,List.map_append,sum_append,item_row,ih,List.sum_cons,
      List.flatMap_cons,List.map_append,sum_append,List.map_cons,List.sum_cons,
      Function.comp_apply]
    omega

/-- Moving the centers next to their tips preserves the cost of
    every additive function of the coordinates. -/
theorem reorder :
    ((order R).map f).sum = ((ports R).map f).sum := by
  have items : (R.outputs.map (f ∘ item R)).sum =
      ((names R.items).map (f ∘ center)).sum + (R.tokens.map (f ∘ tip)).sum :=
    item_sum R f _
  simp only [order,tail,ports,List.map_cons,List.map_append,List.map_map,
    List.map_nil,List.sum_cons,List.sum_nil,sum_append,items]
  omega

theorem weight_eq (A : Kit rank) :
    weight (names (packet R).width) ((packet R).exampleAt A) =
      weight (ports R) (PurePin.sample A (h R)) := by
  let fee := fun k => Colouring.size (Pattern.lift (A.spine k) : Pattern rank Empty)
  have eq := congrArg (List.map fee) ((Packet.height_list (packet R)).trans (labels_eq R))
  simp only [List.map_map] at eq
  exact (congrArg List.sum eq).trans (reorder R (fee ∘ h R))

theorem original (A : Kit rank) :
    Packet.written A (packet R) = PurePin.Blocks.cost R A := by
  rw [PurePin.Blocks.cost,←weight_eq,Packet.volume,Packet.exact_written,
    Packet.cells,width_eq,count,(lengths R).1,(lengths R).2, (PurePin.Blocks.size R).1,
    (PurePin.Blocks.size R).2.1,(PurePin.Blocks.size R).2.2]
  omega

theorem original_bounds (A : Kit rank) (promise : R.Three) :
    let n := PurePin.Blocks.scale R
    n^2 * rank A.g ≤ 9*PurePin.Blocks.cost R A ∧
    PurePin.Blocks.cost R A ≤ (10+10*rank A.g)*(n+1)^2 := by
  rw [←original]
  exact ⟨written_lower A promise,written_degree A promise⟩

end JCA.PureRun
