import JCA.Designated.Permission

namespace JCA.Designated.DAG
open Pattern Certificate

variable {S : Type} {rank : S → Nat} {n : Nat}
    {U K T : Mask n} {order : Comparison n} [DecidablePred T]
    {mode : Rule} {pub : Comparison n} {priv : Mask n} {E D C : System rank n}
    {η : Inputs rank n} {L r : Nat}

/-- Reverse the roles of the stages. Replay ordinary relevance at the
    first MGU. Use the second stage to justify the read permissions at
    the specialized game values. -/
theorem share_game (W : Written D C) (A : Alphabet rank) (arity : ∀ g, rank g ≤ r)
    (p : Prepared U K order T mode D C pub priv L E η)
    (game : Leading U T (reads pub priv) (embed (E ++ D))) :
    ∃ F, F.length ≤ n ∧ Shared (bound n W.nodes.length L r) F ∧
      Single U K order T mode D C pub priv F ∧
      ShortPermission U T pub (F ++ D) (siteBound n W.nodes.length L) := by
  obtain ⟨ps,run,len⟩ := guided_fin p.active
  obtain ⟨M,h,b,ptr,ins⟩ := inspections W p.size run len p.active p.shallow
  obtain ⟨τ,G,g⟩ := (permission_iff A).mp game
  let μ := compose ps
  let σ := combined τ G
  obtain ⟨z⟩ := has_zero A.base
  let R := Frontier.first z M (sides E) μ σ
  let Q := Frontier.second z M (sides E) μ σ (run.factors g.unifies)
  obtain ⟨full,fixed,force⟩ := ins _ R.preserves
  have check := replay A W R ptr run.mgu p.active p.relevance fixed force
  have kept := escape A full ⟨R.hole,fun _ _ occ => R.scope occ⟩ p.normal p.escape
  let ms := (Frontier.phase z M (sides E) μ σ).later
  have le : ms.length ≤ siteBound n W.nodes.length L := by
    simp only [ms,Frontier.phase,List.length_map]
    exact Nat.le_trans (List.length_filter_le _ _) b
  have pre : applyAll Q.change (E ++ D) = applyAll R.change E ++ D := by
    have eq : D.map (applyEq R.change) = D := by
      have id : D.map (applyEq R.change) = D.map id := by
        apply List.map_congr_left
        intro e m
        rw [applyEq,fixed _ (W.premise _ m).1,fixed _ (W.premise _ m).2]
        rfl
      rw [id,List.map_id]
    rw [applyAll,List.map_append]
    exact congrArg _ eq
  have unifies := equations Q g.unifies
  rw [pre] at unifies
  have small := small_permission z ms g unifies le
  have valid : Leading U T (reads pub priv) (embed (applyAll R.change E)) :=
    by
      obtain ⟨τ',G',ok,_⟩ := small
      exact (permission_iff A).mpr ⟨_,_,ok.allowed,ok.plays,fun e m =>
        ok.unifies e (List.mem_append_left _ m)⟩
  refine ⟨applyAll R.change E,?_,shared z arity b p.size,
    single_iff.mpr ⟨kept,valid,check⟩,small⟩
  simpa only [applyAll,List.length_map] using p.size

/-- Round 37, empty-premise case. The output includes polynomial
    bounds on the presentation, the substitutions and the original
    game strategies for completely unrestricted permission matrices. -/
theorem top_certificate (W : Written [] C) (A : Alphabet rank) (arity : ∀ g, rank g ≤ r) :
    HasLead U K order T mode (fun _ : Unit => []) (fun _ => C) pub priv ↔
      ∃ E, E.length ≤ n ∧ Shared (certificateBound n W.nodes.length r) E ∧
        Single U K order T mode [] C pub priv E ∧
        ShortPermission U T pub E (siteBound n W.nodes.length (limit n W.nodes.length)) := by
  constructor
  · intro ok
    obtain ⟨_,_,p⟩ := prepare_inputs W A (by simp [InputOnly]) ok
    have g := share_game W A arity p (by rw [List.append_nil]; exact p.leading)
    simpa only [List.append_nil,certificateBound] using g
  · exact fun ⟨_,_,_,h,_⟩ => ⟨_,_,h⟩

end JCA.Designated.DAG
