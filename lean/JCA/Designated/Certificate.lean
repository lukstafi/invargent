import JCA.Designated.Prepared

namespace JCA.Designated.DAG
open Pattern Certificate

variable {S : Type} {rank : S → Nat} {n : Nat}
    {U K T : Mask n} {order : Comparison n} [DecidablePred T]
    {mode : Rule} {pub : Comparison n} {priv : Mask n} {E D C : System rank n}
    {η : Inputs rank n} {L r : Nat}

theorem share_closed (W : Written D C) (A : Alphabet rank) (arity : ∀ g, rank g ≤ r)
    (closed : PublicClosed U T pub) (p : Prepared U K order T mode D C pub priv L E η) :
    ∃ F, F.length ≤ n ∧ Shared (bound n W.nodes.length L r) F ∧
      Single U K order T mode D C pub priv F := by
  obtain ⟨ps,run,len⟩ := guided_fin p.active
  obtain ⟨M,h,b,ptr,ins⟩ := inspections W p.size run len p.active p.shallow
  have active : Holds E η := fun _ m => p.active _ (List.mem_append_left _ m)
  obtain ⟨μ,mgu⟩ := mgu_of_holds active
  let σ := compose ps
  have instanceOf : ∀ i, (μ i).sub σ = σ i := mgu.factors
    (fun _ m => run.unifies _ (List.mem_append_left _ m))
  obtain ⟨z⟩ := has_zero A.base
  let R := Frontier.first z M (sides E) μ σ
  let Q := Frontier.second z M (sides E) μ σ instanceOf
  obtain ⟨full,fixed,force⟩ := ins _ Q.preserves
  have check := replay A W Q ptr run.mgu p.active p.relevance fixed force
  have game := wins A (I := publicGame U T pub) R (Frontier.Phase.first_scope _) mgu
    ((public_iff U T pub priv A closed E).mp p.leading)
  have kept := escape A full ⟨Q.hole,fun _ _ occ => Q.scope occ⟩ p.normal p.escape
  refine ⟨applyAll Q.change E,?_,shared z arity b p.size,single_iff.mpr
    ⟨kept,(public_iff U T pub priv A closed _).mpr game,check⟩⟩
  simpa only [applyAll,List.length_map] using p.size

def certificateBound (n m r : Nat) := bound n m (limit n m) r

/-- Round 37. One polynomial bounds a shared graph for the whole
    presentation, including arbitrary weak equations, under every
    prefix-closed public read policy and every comparison. -/
theorem certificate (W : Written D C) (A : Alphabet rank) (arity : ∀ g, rank g ≤ r)
    (closed : PublicClosed U T pub) :
    HasLead U K order T mode (fun _ : Unit => D) (fun _ => C) pub priv ↔
      ∃ E, E.length ≤ n ∧ Shared (certificateBound n W.nodes.length r) E ∧
        Single U K order T mode D C pub priv E := by
  constructor
  · intro ok
    obtain ⟨_,_,p⟩ := prepare_closed W A closed ok
    exact share_closed W A arity closed p
  · exact fun ⟨_,_,_,h⟩ => ⟨Empty,_,h⟩

end JCA.Designated.DAG
