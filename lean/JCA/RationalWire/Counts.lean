import JCA.RationalWire.Compiler

namespace JCA.RationalWire
open RationalTrees RationalReplay
variable {X Q Y : Type}

variable (xs : Binary.Cover X) (qs : Binary.Cover Q)

set_option maxRecDepth 4096 in
theorem test_count : (tests Pins.ports).items.length = 72 := by decide

theorem sum_count (ys : Binary.Cover Y) :
    (xs.sum ys).items.length = xs.items.length + ys.items.length := by
  simp [Binary.Cover.sum]

theorem product_count (ys : Binary.Cover Y) :
    (product xs ys).items.length = xs.items.length * ys.items.length := by
  unfold product
  exact Pins.scaled _ _ _ (fun _ => List.length_map _)

theorem ordinary_count : (internals xs).items.length = xs.items.length * 545 := by
  rw [internals,wires,sum_count,product_count,sum_count,product_count,
    Pins.monitors_count,test_count,show fields.items.length = 4 from rfl,
    show indices.items.length = 16 from rfl]
  omega

theorem slot_count :
    (roster xs qs).items.length = qs.items.length + xs.items.length * 992 := by
  rw [roster,sum_count,Pins.slots_count]

theorem premise_count (p : PinsFor X Q) (b : Bool) :
    (premise (roster xs qs).items (assignment p b)).length =
      qs.items.length + xs.items.length * 992 := by
  rw [premise,equations,List.length_map,slot_count]

theorem conclusion_count (b : Bool) (C : System X (Q ⊕ X)) :
    (output xs b C).length = C.length + xs.items.length * 288 := by
  rw [output,List.length_append,liftBase,List.length_map,wiring,List.length_map,
    checks,product_count,Pins.monitors_count,test_count,Nat.mul_assoc]

end JCA.RationalWire
