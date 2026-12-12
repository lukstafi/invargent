import JCA.Designated.Replay

namespace JCA.Designated.DAG
open Pattern Certificate

variable {S : Type} {rank : S → Nat} {n : Nat}
    (U K : Mask n) (order : Comparison n) (T : Mask n) [DecidablePred T]
    (mode : Rule) (D C : System rank n) (pub : Comparison n) (priv : Mask n)

structure Prepared (L : Nat) (E : System rank n) (η : Inputs rank n) : Prop where
  size : E.length ≤ n
  normal : Normal U K order mode E
  escape : Escape U K order mode (embed E)
  leading : Leading U T (reads pub priv) (embed E)
  active : Holds (E ++ D) η
  shallow : Shallow (E ++ D) η L
  relevance : ∀ t, Holds E t → Holds D t → Holds C t

variable {U K order T mode D C pub priv} {E : System rank n} {η : Inputs rank n}
    {L : Nat}

theorem equivalent {F : System rank n} (eq : ∀ t, Holds F t ↔ Holds E t)
    (v : Leading U T (reads pub priv) (embed E)) :
    Leading U T (reads pub priv) (embed F) := by
  obtain ⟨σ,a,p,l,w⟩ := (by_substitution ..).mp v
  exact (by_substitution ..).mpr ⟨σ,a,p,l,fun t => (holds_map ..).mpr
    ((eq _).mpr ((holds_map ..).mp (w t)))⟩

theorem prepare (small : E.length ≤ n) (esc : Escape U K order mode (embed E))
    (valid : Leading U T (reads pub priv) (embed E)) (active : Holds E η) (d : Holds D η)
    (short : Shallow (E ++ D) η L) (rel : ∀ t, Holds E t → Holds D t → Holds C t) :
    ∃ F, Prepared U K order T mode D C pub priv L F η := by
  obtain ⟨F,size,norm,kept,s,eq⟩ := normalize esc small active
    (L := L) (fun _ m => short _ (List.mem_append_left _ m))
  exact ⟨F,size,norm,kept,equivalent eq valid,
    fun e m => (List.mem_append.mp m).elim ((eq _).mpr active e) (d e),
    fun e m => (List.mem_append.mp m).elim (s e)
      (fun hit => short _ (List.mem_append_right _ hit)),
    fun t h => rel t ((eq _).mp h)⟩

theorem prepare_closed (W : Written D C) (A : Alphabet rank) (closed : PublicClosed U T pub)
    (ok : HasLead U K order T mode (fun _ : Unit => D) (fun _ => C) pub priv) :
    ∃ F θ, Prepared U K order T mode D C pub priv (limit n W.nodes.length) F θ := by
  obtain ⟨_,small,h⟩ := core.mp ok
  obtain ⟨esc,v,⟨t,e,d⟩,r⟩ := single_iff.mp h
  obtain ⟨P,_,_,_,size,kept,hit,pre,short,post⟩ := compress W A t small esc e d r
  have valid := (public_iff U T pub priv A closed _).mpr
    (project_wins P A e ((public_iff U T pub priv A closed _).mp v))
  obtain ⟨F,g⟩ := prepare size.1 kept valid hit pre short post
  exact ⟨F,_,g⟩

theorem prepare_inputs (W : Written D C) (A : Alphabet rank)
    (inputs : InputOnly (retained U T) D)
    (ok : HasLead U K order T mode (fun _ : Unit => D) (fun _ => C) pub priv) :
    ∃ F θ, Prepared U K order T mode D C pub priv (limit n W.nodes.length) F θ := by
  obtain ⟨E,small,h⟩ := core.mp ok
  obtain ⟨σ,j⟩ := joint_of_inputs priv inputs h
  obtain ⟨γ,e,d⟩ := joint_active j
  obtain ⟨P,extra,_,_,size,kept,hit,pre,short,post⟩ :=
    compress W A γ small j.escape e d j.relevance
  have wins := project_wins (swap P extra) A ((holds_map E σ γ).mpr e) j.validity
  rw [swap_map P extra σ rfl] at wins
  have valid := (by_substitution U T pub priv _).mpr
    ⟨_,⟨fun i hi => by rw [j.allowed.1 i hi,Plan.hole],
      fun i hi x occ => j.allowed.2 i hi x ((swap P extra).scope _ _ occ)⟩,wins⟩
  obtain ⟨F,g⟩ := prepare size.1 kept valid hit pre short post
  exact ⟨F,_,g⟩

end JCA.Designated.DAG
