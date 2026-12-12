import JCA.Designated.Inputs

namespace JCA.Designated
open Pattern Certificate

variable {S : Type} {rank : S → Nat} {n : Nat}
    {U K : Mask n} {order : Comparison n} {T : Mask n} [DecidablePred T]
    {mode : Rule} {pub : Comparison n} {priv : Mask n} {E C : System rank n}

theorem stronger_implies (entails : ∀ t, Holds E t → Holds C t)
    (valid : Leading U T (reads pub priv) (embed E)) :
    Leading U T (reads pub priv) (embed C) := by
  obtain ⟨σ,a,p,l,v⟩ := (by_substitution ..).mp valid
  exact (by_substitution ..).mpr ⟨σ,a,p,l,fun t =>
    (holds_map ..).mpr (entails _ ((holds_map ..).mp (v t)))⟩

theorem top_necessary
    (yes : HasLead U K order T mode (fun _ : Unit => []) (fun _ => C) pub priv) :
    Leading U T (reads pub priv) (embed C) := by
  obtain ⟨_,_,ok⟩ := core.mp yes
  obtain ⟨_,v,_,r⟩ := single_iff.mp ok
  exact stronger_implies (fun t h => r t h (by simp [Holds])) v

theorem top_single (base : Tree rank) (esc : Escape U K order mode (embed C))
    (ok : Leading U T (reads pub priv) (embed C)) :
    Single U K order T mode [] C pub priv C := by
  obtain ⟨g,h⟩ := free_inputs _ _ _ _ base ok Empty.elim
  exact single_iff.mpr ⟨esc,ok,⟨g,(embed_holds ..).mp h,by simp [Holds]⟩,fun _ a _ => a⟩

/-- For any conclusion that already passes the selected escape test,
    checking it as a matrix decides existence under a true premise. -/
theorem top_iff (base : Tree rank) (esc : Escape U K order mode (embed C)) :
    HasLead U K order T mode (fun _ : Unit => []) (fun _ => C) pub priv ↔
      Leading U T (reads pub priv) (embed C) :=
  ⟨top_necessary,fun h => ⟨_,_,top_single base esc h⟩⟩

variable [DecidableEq S] [DecidablePred U] [DecidableRel pub] [DecidablePred priv]

theorem top_check (A : Alphabet rank) (esc : Escape U K order mode (embed C)) :
    (find U T (reads pub priv) [] A.base (embed C)).isSome ↔
      HasLead U K order T mode (fun _ : Unit => []) (fun _ => C) pub priv := by
  rw [top_iff A.base esc]
  exact find_iff _ _ _ _ _ _ A (fun x => nomatch x)

end JCA.Designated
