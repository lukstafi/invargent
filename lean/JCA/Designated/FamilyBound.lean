import JCA.Designated.Pooled

namespace JCA.Designated.Family
open Pattern Certificate

variable {S I : Type} {rank : S → Nat} {n : Nat}
    {U K T : Mask n} {order : Comparison n} [DecidablePred T]
    {mode : Rule} {D C : I → System rank n} {pub : Comparison n} {priv : Mask n}
    {rows : List I} (all : ∀ i, i ∈ rows) (W : Written (joined D rows) (joined C rows))

include all in
theorem small_iff (A : Alphabet rank) (packing : Packing rank)
    (policy : PublicClosed U T pub ∨ ∀ i, InputOnly (retained U T) (D i)) :
    Common U K order T mode D C pub priv ↔
      ∃ E, Small (symbols packing W.nodes) (limit n W.nodes.length rows.length) E ∧
        Good U K order T mode D C pub priv E := by
  rw [common_core]
  refine ⟨?_,fun ⟨E,b,ok⟩ => ⟨E,b.1.1,ok⟩⟩
  rintro ⟨E,size,esc,v,⟨t,e,d⟩,rel⟩
  rcases policy with closed | inputs
  · obtain ⟨P,_,full,small,ordinary⟩ := pooled all W A packing t size e d rel
    exact ⟨_,small,project_escape P A e full esc,(public_iff U T pub priv A closed _).mpr
      (project_wins P A e ((public_iff U T pub priv A closed _).mp v)),ordinary⟩
  · obtain ⟨σ,a,play,l,win⟩ := (by_substitution U T pub priv E).mp v
    let γ := play t
    let η := fun i => (σ i).eval γ
    have active : Holds E η := (holds_map ..).mp (win t)
    have pre (i : I) : Holds (D i) η := by
      apply input_substitution (inputs i) _ (d i)
      intro j hj
      rw [show η j = (σ j).eval γ from rfl,a.1 j hj.2,eval]
      exact (l.1 j hj.1 t).symm
    obtain ⟨P,extra,full,small,ordinary⟩ := pooled all W A packing γ size active pre rel
    have wins := project_wins (swap P extra) A (win t)
      (show (originalGame U).Wins (E.map (Eqn.map σ)) from ⟨play,l,win⟩)
    rw [swap_map P extra σ rfl] at wins
    exact ⟨_,small,project_escape P A active full esc,(by_substitution U T pub priv _).mpr
      ⟨_,⟨fun i hi => by rw [a.1 i hi,Plan.hole],
        fun i hi x occ => a.2 i hi x ((swap P extra).scope _ _ occ)⟩,wins⟩,ordinary⟩

end JCA.Designated.Family
