import InvarGenT.Multi.Stabilize

namespace InvarGenT.Lattice.Multi.Task
variable {p : Order} (D : Task p)
variable {v : Point p} {d : Direction} {t u : Terms p} {r : Reading}

theorem fill_mono (le : (pattern d v t).Below (pattern d v u)) (s : Tree p) :
    (D.fill v t).val s = d.bit → (D.fill v u).val s = d.bit := by
  have bit (x : Name) : v.val (t x) = d.bit → v.val (u x) = d.bit := by
    simpa only [pattern,beq_iff_eq] using le x
  cases d with
  | low =>
    have up : Point.Above s.reads (D.fill v t) (D.fill v u) := by
      refine ⟨fun _ h => h, fun x _ => ?_⟩
      by_cases m : x ∈ D.hidden
      · simpa only [fill,write,if_pos m] using bit x
      · simp [fill,write,m]
    exact Point.up up (fun _ h => h)
  | high =>
    have up : Point.Above s.reads (D.fill v u) (D.fill v t) := by
      refine ⟨fun _ h => h,fun x _ => ?_⟩
      by_cases m : x ∈ D.hidden
      · simp only [fill,write,if_pos m]
        intro yes
        cases eq : v.val (t x) with
        | true => rfl
        | false => exact (Bool.eq_false_iff.mp (bit x eq) yes).elim
      · simp [fill,write,m]
    exact fun no => Bool.eq_false_iff.mpr fun yes =>
      Bool.eq_false_iff.mp no (Point.up up (fun _ m => m) yes)

/-- Every round is forced by just the single-name heads. No restriction
    on the remaining comparisons is needed for this invariant. -/
theorem round_bound (d : Direction) (ok : (D.fill v t).satisfies D.goals) (n : Nat) :
    (pattern d v (D.rounds d n)).Below (pattern d v t) := by
  induction n with
  | zero =>
    intro x hit
    cases d <;> simp [pattern,rounds,extreme,Direction.bit,Point.val,Tree.eval,
      Point.atBit,boolDL] at hit
  | succ n ih =>
    intro x hit
    rcases (D.advance_pattern ..).mp hit with old | ⟨hx,e,m,eq,on⟩
    · exact ih _ old
    have yes := (d.edge_iff _ e).mp (ok e m) (D.fill_mono ih _ on)
    rw [eq] at yes
    simpa only [pattern,beq_iff_eq,Point.val,Tree.eval,fill,write,if_pos hx] using yes

theorem direct_local (pureBounds : D.Pure d) (ok : D.Local t) : D.Local (D.direct d) := by
  intro v pre e m
  apply (d.edge_iff (D.fill v (D.direct d)) e).mpr
  intro hit
  rcases pureBounds e m with test | ⟨x,hx,eq,_⟩
  · have le := D.round_bound d (v:=v) (t:=t) (ok v pre) D.hidden.length
    have same : Point.Same (d.head e).reads (D.fill v (D.direct d)) (D.fill v t) := by
      refine ⟨rfl,fun x mx => ?_⟩
      simp only [fill,write,if_neg (test _ mx)]
    rw [same.agree _ (fun _ h => h)]
    exact (d.edge_iff _ e).mp (ok v pre _ m) (D.fill_mono le _ hit)
  · exact D.direct_bound d v m hx eq hit

/-- Relative optimality. Outside the premise the comparison with a
    competing solution need not hold. -/
theorem direct_extreme (d : Direction) (ok : D.Works r t)
    (a : Model p) (ha : r.accepts a) (ρ : Name → a.d.V) (pre : Satisfies a ρ D.pre)
    (x : Name) :
    match d with
    | .low => a.d.le ((D.direct d x).eval a ρ) ((t x).eval a ρ)
    | .high => a.d.le ((t x).eval a ρ) ((D.direct d x).eval a ρ) := by
  have live : r.Live D.pre := ⟨a,ha,ρ,pre⟩
  have claim (v : Point p) (h : v.satisfies D.pre) :
      v.val (D.direct d x) = d.bit → v.val (t x) = d.bit := by
    have pass := (D.local_iff live t).mpr ok v h
    simpa only [pattern,beq_iff_eq,direct] using
      D.round_bound d (v:=v) (t:=t) pass D.hidden.length x
  cases d with
  | low => exact (Reading.reduction live ⟨D.direct .low x,t x⟩).mpr claim a ha ρ pre
  | high =>
    apply (Reading.reduction live ⟨t x,D.direct .high x⟩).mpr _ a ha ρ pre
    intro v h
    change v.val (t x) → v.val (D.direct .high x)
    intro yes
    cases eq : v.val (D.direct .high x) with
    | true => rfl
    | false => exact (Bool.eq_false_iff.mp (claim _ h eq) yes).elim

def validate (r : Reading) (t : Terms p) :=
  D.goals.all fun e =>
    match r with
    | .finiteJoins => Lattice.valid D.pre (D.instantiate t e)
    | .pairs => Pair.entails D.pre (D.instantiate t e)

theorem validate_iff (r : Reading) (t : Terms p) : D.validate r t ↔ D.Works r t := by
  rw [validate,List.all_eq_true]
  cases r <;>
    simp only [Lattice.valid_iff,Pair.entails_iff,Entails,Pair.Valid,D.inst_iff] <;>
    exact ⟨fun h a good ρ pre e m => h _ m a good ρ pre,
      fun h e m a good ρ pre => h a good ρ pre e m⟩

/-- No table construction or term-pool search. Final validation suffices
    for a complete test whenever the syntactic pure-bound test passes. -/
theorem direct_iff (r : Reading) (h : D.Pure d) :
    D.validate r (D.direct d) ↔ D.Solvable r := by
  rw [validate_iff]
  constructor
  · exact fun ok => ⟨_,D.direct_scope h,ok⟩
  · rintro ⟨t,_,ok⟩
    by_cases live : r.Live D.pre
    · exact (D.local_iff live _).mp (D.direct_local h ((D.local_iff live t).mpr ok))
    · exact D.vacuous live _

end InvarGenT.Lattice.Multi.Task
