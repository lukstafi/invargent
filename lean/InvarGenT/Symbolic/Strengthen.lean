import InvarGenT.Symbolic.Fresh

namespace InvarGenT.Symbolic
open Form
variable {L : Language}

/-- Residual order and lattice variables are strengthened together.
    SatEx tests inhabitation, which needs a model rather than a term. -/
def strengthen (needs : Name → Bool) : Form L → Form L
  | .and p q => .and (strengthen needs p) (strengthen needs q)
  | .imp ps p => .imp ps (strengthen needs p)
  | .all xs p => .all xs (strengthen needs p)
  | .ex xs p => .all (xs.filter needs)
      (.ex (xs.filter fun x => !needs x) (strengthen needs p))
  | f => f

/-- Choose the same supplied closed term for each strengthened variable
    at every valuation. A bottom element suffices for both sorts. -/
def Fixed (needs : Name → Bool) (base : Values L) (w : L.World) (ρ : Values L) :
    Form L → Prop
  | .and p q => Fixed needs base w ρ p ∧ Fixed needs base w ρ q
  | .imp ps p => atoms w ρ ps → Fixed needs base w ρ p
  | .all xs p => ∀ τ, Fixed needs base w (write xs ρ τ) p
  | .ex xs p => ∃ τ, (∀ x ∈ xs, needs x → τ x = base x) ∧ Fixed needs base w (write xs ρ τ) p
  | f => Holds w ρ f

theorem combine_write (needs : Name → Bool) (base ρ τ : Values L) (xs : List Name) :
    write (xs.filter (fun x => !needs x)) (write (xs.filter needs) ρ base) τ =
      write xs ρ (fun y => if needs y then base y else τ y) := by
  funext x
  by_cases m : x ∈ xs <;> cases h : needs x <;> simp [write,m,h]

theorem strengthen_fixed (needs : Name → Bool) (base : Values L) (w : L.World)
    (ρ : Values L) (f : Form L) :
    Holds w ρ (strengthen needs f) → Fixed needs base w ρ f := by
  induction f generalizing ρ with
  | and p q ih jh => exact fun h => ⟨ih _ h.1,jh _ h.2⟩
  | imp _ p ih => exact fun h a => ih _ (h a)
  | all xs p ih => exact fun h τ => ih _ (h τ)
  | ex xs p ih =>
    rw [strengthen,holds_all]
    intro h
    obtain ⟨τ,ok⟩ := (holds_ex ..).mp (h base)
    rw [combine_write] at ok
    exact ⟨_,fun _ _ m => if_pos m,ih _ ok⟩
  | _ => exact id

theorem Fixed.sound {needs : Name → Bool} {base : Values L} {w : L.World}
    {ρ : Values L} {f : Form L} (ok : Fixed needs base w ρ f) : Holds w ρ f := by
  induction f generalizing ρ with
  | and p q ih jh => exact ⟨ih ok.1,jh ok.2⟩
  | imp _ p ih => exact fun h => ih (ok h)
  | all xs p ih => exact fun τ => ih (ok τ)
  | ex xs p ih =>
    obtain ⟨τ,_,h⟩ := ok
    exact ⟨τ,ih h⟩
  | _ => exact ok

end InvarGenT.Symbolic
