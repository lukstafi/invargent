import JCA.Unary.Examples
import JCA.Unary.Produce
import JCA.Unary.Doubling

namespace JCA.Unary.Examples

/-- The input has eight symbols and two unknowns. -/
def answer := [false,true,false,false,false,false,false,false,
               true,true,false,false,false,false,false,false]

theorem replay : Bits.check unique answer := by decide
theorem truncated : Bits.check unique answer.tail = false := by decide
theorem changed : Bits.check unique (true :: answer.tail) = false := by decide
theorem impossible : Bits.produce half = none := by decide
theorem no_alphabet : Bits.produce noLetters = some (List.replicate 6 false) := by decide
theorem short : Bits.produce unique = some answer := by decide

theorem replayed_assignment :
    Solves unique (instantiate unique (Bits.decode unique answer)) := Bits.sound replay

/-- Ten steps already force a word longer than the bit string
    representing all eleven lengths together. -/
theorem long_word : (∀ σ, Solves (Doubling.chain 10) σ → (σ 10).length = 1024) ∧
    ∃ bs, bs.length = 352 ∧ Bits.check (Doubling.chain 10) bs := by
  refine ⟨fun _ h => Doubling.exponential h,?_⟩
  obtain ⟨bs,_,yes⟩ := Bits.complete (Doubling.sat 10)
  exact ⟨bs,((Bits.check_iff _ _).mp yes).1.trans (by decide),yes⟩

end JCA.Unary.Examples
