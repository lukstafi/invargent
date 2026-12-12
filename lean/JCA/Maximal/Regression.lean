import JCA.Maximal.Two
import JCA.Maximal.Choose
import JCA.Maximal.Optimal
import JCA.Maximal.PairSamples
import JCA.Maximal.Plain

namespace JCA.Maximal.Example

theorem counts :
    (prunings seed).length = 320 ∧
    (Search.candidates seed).length = 17 ∧
    (pool U rows D C seed).length = 7 ∧
    (Uniform.pool U rows D C seed).length = 5 := by decide +kernel

theorem equation_input :
    (checked U rows D C a (Decision.Finite.emit U seed)).map List.length = some 3 ∧
    (Uniform.maximize U rows D C a (Uniform.emit seed)).map List.length = some 2 := by
  decide +kernel

theorem presentation_matters :
    check U rows D C (Decision.Finite.emit U first) ∧
    Uniform.check U rows D C (Decision.Finite.emit U first) = false ∧
    Uniform.check U rows D C (Uniform.emit first) := by decide

theorem local_checks :
    (Relax.neighbors seed).length = 18 ∧
    (Relax.improve U rows D C a seed).isSome ∧
    (Relax.improve U rows D C a first).isNone ∧
    same (Relax.one U rows D C a seed) first := by decide +kernel

theorem incompatible_seeds :
    (several U rows D C a first [second]).length = 0 ∧
    (several U rows D C a seed [first]).length = 1 := by decide +kernel

def tower : Samples.Tower rank := ⟨a,.atom false,.pair,by decide,by decide⟩

theorem distinguishing :
    (Samples.Bits.length first = 3 ∧ Samples.Bits.length second = 2) ∧
    (Samples.Bits.counterexample first alphabet second).isSome ∧
    (Samples.Bits.counterexample seed alphabet third).isNone ∧
    (tower.counterexample first second).isSome := by
  have lengths (Q : Triple Nat) (k : Nat) (lo : ¬ (Samples.Bits.support Q).length + 2 ≤ 2 ^ k)
      (hi : (Samples.Bits.support Q).length + 2 ≤ 2 ^ (k + 1)) :
      Samples.Bits.length Q = k + 1 := by
    rw [← Samples.Bits.length_iff] at lo hi
    omega
  refine ⟨⟨lengths first 2 (by decide) (by decide),lengths second 1 (by decide) (by decide)⟩,
    ?_,?_,by decide +kernel⟩
  · rw [Option.isSome_iff_ne_none,Ne,Samples.Bits.counterexample_iff]
    exact Forced.incomparable.2
  · rw [Option.isNone_iff_eq_none,Samples.Bits.counterexample_iff]
    exact ((three _).mpr (.inr (.inr rfl))).2

theorem genuine_counterexample :
    ∃ g, tower.counterexample first second = some g ∧ inst first g ∧ ¬ inst second g := by
  obtain ⟨g,h⟩ := Option.isSome_iff_exists.mp distinguishing.2.2.2
  exact ⟨g,h,Samples.difference_some a second alphabet h⟩

end JCA.Maximal.Example
