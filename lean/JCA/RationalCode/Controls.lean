import JCA.RationalCode.Size

namespace JCA.RationalCode.Controls
open RationalTrees RationalReplay

def xs : Binary.Cover Unit := ⟨[()],by simp⟩
def m : Monitor Unit := ⟨(),false,false⟩
def first : Letter Unit := .tag m false 0
def next : Letter Unit := .tag m false 1

/-- Two different letters may now have one wrapper. The index is part
    of the written term and keeps them distinct. -/
theorem shared_wrapper :
    head first = head next ∧ number xs first = 6 ∧ number xs next = 9 := by
  decide

theorem distinct_values :
    encode xs (tag m false 0) ≠ encode xs (tag m false 1) := by
  intro h
  have e := congrArg (decode xs) h
  rw [decode_encode,decode_encode] at e
  have : Letter.tag m false 0 = Letter.tag m false 1 := (Rational.Tree.node.inj e).1
  contradiction

/-- A tag numeral under the wrong wrapper decodes to the fallback atom. -/
theorem wrong_wrapper :
    decode xs (pack (.clock false) (numeral (number xs first))) = atom := by
  have bad : ¬ ∃ f, Recognizes xs (.clock false) (numeral (number xs first)) f := by
    rintro ⟨f,h,_,eq⟩
    have same : first = f := (Pins.letters xs).number_inj (numeral_inj eq)
    subst f
    contradiction
  rw [decode,pack,Rule.map_node]
  change unbox xs (.clock false) (numeral (number xs first)) = _
  rw [unbox,dif_neg bad]

theorem no_relabel {l r : Unit → Rational.Tree rank} (free : Fresh l) :
    ¬ Generated l r (numeral (number xs first)) (numeral (number xs next)) := by
  intro h
  have eq : next = first := (Pins.letters xs).number_inj (numeral_inj (match_numeral free h))
  contradiction

end JCA.RationalCode.Controls
