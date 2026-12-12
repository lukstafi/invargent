import JCA.Designated.Budget

namespace JCA.Designated.Seed
open Pattern Certificate

variable {S X B : Type} {rank : S → Nat} {n : Nat} {U K T : Mask n}
    [DecidablePred T] {order : Comparison n} {mode : Rule} {R : Read n B}
    {pub : Comparison n} {priv : Mask n} {E F : Matrix rank n B}

theorem congruent (eq : ∀ θ, Holds F θ ↔ Holds E θ) :
    projects F = projects E ∧ (Leading U T R E → Leading U T R F) := by
  constructor
  · funext g
    apply propext
    exact exists_congr fun _ => eq _
  · rintro ⟨w,h,v⟩
    refine ⟨w,h,fun b => ?_⟩
    obtain ⟨p,l,win⟩ := v b
    exact ⟨p,l,fun t => (valid_holds ..).mpr ((eq _).mpr ((valid_holds ..).mp (win t)))⟩

variable (U K : Mask n) (order : Comparison n) (T : Mask n) [DecidablePred T]
    (mode : Rule) [DecidablePred U] [DecidablePred K]
    [DecidableRel order] [DecidableEq S] (a : Tree rank) (Q : Maximal.Tuple rank n X)
    (packing : Packing rank)

def candidates :=
  lists (atoms U K order a Q packing mode (Maximal.width Q)) (budget U T)

/-- Given a public pattern Q, this finite list contains a presentation
    of every admissible relation above Q, even when a competitor may
    have infinitely many names available. The list uses no read policy
    and no branch data. -/
theorem covers (A : Alphabet rank) (s : Escape U K order mode E)
    (v : Leading U T (reads pub priv) E) (above : Maximal.Above (projects E) (inst Q)) :
    ∃ F ∈ candidates U K order T mode a Q packing, projects F = projects E ∧
      Escape U K order mode F ∧ Leading U T (reads pub priv) F := by
  obtain ⟨G,proj,anchor,esc,valid⟩ := bounded_names a Q A s v above
  obtain ⟨H,sub,escape,eq⟩ := finite_atoms U K order a Q packing mode anchor esc
  obtain ⟨θ,sat,_⟩ := anchor
  obtain ⟨ps,run,_⟩ := guided H ((eq _).mpr sat) _ (covered H)
  obtain ⟨F,small,bound,replay⟩ := core_run run
  have same (t) : Holds F t ↔ Holds G t :=
    ⟨fun h => (eq t).mp (replay t h),fun h e m => (eq t).mpr h _ (small.subset m)⟩
  have vH := (congruent (U := U) (T := T) (R := reads pub priv) eq).2 valid
  obtain ⟨sameProj,sameLead⟩ := congruent (U := U) (T := T) (R := reads pub priv) same
  refine ⟨F,(lists_iff ..).mpr ?_,sameProj.trans proj,escape_sublist small escape,
    sameLead valid⟩
  exact ⟨Nat.le_trans bound (pivot_bound U T A run vH),fun _ m => sub (small.subset m)⟩

end JCA.Designated.Seed
