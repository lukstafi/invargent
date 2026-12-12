import JCA.Unary.GuardNumber

namespace JCA.Unary.Guarded
variable {A X B U : Type}

theorem tiny (a : U) (v : Nat → Bool) (x : Words.ThreeSAT.Var Nat) :
    (Words.ThreeSAT.valuation a v x).length ≤ 2 := by
  have one (l : Words.ThreeSAT.Literal Nat) : (Words.ThreeSAT.word a v l).length ≤ 1 := by
    unfold Words.ThreeSAT.word
    split <;> simp
  cases x with
  | inl l => exact Nat.le_trans (one l) (by decide)
  | inr c =>
    simp only [Words.ThreeSAT.valuation,List.length_tail,List.length_append]
    have := one c.1
    have := one c.2.1
    have := one c.2.2
    omega

variable [Subsingleton A] [DecidableEq X] [DecidableEq B]
variable (a : U) (cs : Words.CNF B) (gs : GuardList A X B) (es : System A X)

def writeWords (v : Nat → Bool)
    (i : Fin (Words.pool (reduce a cs gs es)).length) : List U :=
  Words.ThreeSAT.valuation a v (Words.pool (reduce a cs gs es))[i]

theorem writeWords_ok {v : Nat → Bool} (h : CNF.Models v (compile cs gs es)) :
    Words.Satisfies (writeWords a cs gs es v) (Words.number (reduce a cs gs es)) := by
  intro e m
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp m
  have ok := Words.ThreeSAT.forward a v h p hp
  obtain ⟨left,right⟩ := Words.Number.covers hp
  exact (Words.Number.write _ _ left).1.trans (ok.trans (Words.Number.write _ _ right).1.symm)

/-- Long inputs can force exponential word lengths. The output system
    admits witnesses of length at most two in every coordinate. -/
theorem tiny_iff :
    (∃ τ, Words.Satisfies τ (Words.number (reduce a cs gs es)) ∧
      ∀ i, (τ i).length ≤ 2) ↔ ∃ σ v, Words.Guarded σ v cs gs es := by
  constructor
  · rintro ⟨τ,h,_⟩
    exact (numbered_iff a cs gs es).mp ⟨τ,h⟩
  · intro yes
    obtain ⟨v,h⟩ := (compile_iff cs gs es).mpr yes
    exact ⟨_,writeWords_ok a cs gs es h,fun _ => tiny a v _⟩

end JCA.Unary.Guarded
