import InvarGenT.Multi.Plan

namespace InvarGenT.Lattice.Multi

namespace System
variable {α : Type} [DecidableEq α] {S : System α} {a : Bits α} {xs : List α}

/-- Follow one forced repair at each step. Keep only the comparisons
    used in the refutation, including its final contradiction. -/
theorem Refuted.small (cover : S.Covered xs) (det : S.Deterministic)
    (no : S.Refuted a) :
    ∃ rs : List (Rule α), rs.length ≤ a.pending xs + 1 ∧
      (∀ r ∈ rs, r ∈ S.rules) ∧ ∀ b, a.Below b → (∀ r ∈ rs, r.holds b) → False := by
  induction no with
  | @step a r m bad _ ih =>
    have one := det _ _ m bad
    cases eq : r.rhs.repair a with
    | nil =>
      refine ⟨[r],by simp,by simp [m],fun b le ok => ?_⟩
      obtain ⟨x,mx,_⟩ := Rule.progress le bad (ok r (.head _))
      rw [eq] at mx
      contradiction
    | cons x rest =>
      rw [eq,List.length_cons] at one
      have nil : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst rest
      have mem : x ∈ r.rhs.repair a := by rw [eq]; exact .head _
      obtain ⟨inScope,off⟩ := Circuit.repairing mem
      have less := Bits.decrease (cover _ m _ inScope) off
      obtain ⟨rs,bound,inc,no⟩ := ih _ mem
      refine ⟨r::rs,by rw [List.length_cons]; omega, List.forall_mem_cons.mpr ⟨m,inc⟩,
        fun b le ok => ?_⟩
      obtain ⟨y,my,on⟩ := Rule.progress le bad (ok r (.head _))
      rw [eq,List.mem_singleton] at my
      subst y
      exact no b (Bits.after le on) (List.forall_mem_cons.mp ok).2

theorem small_core (cover : S.Covered xs) (det : S.Deterministic)
    (no : ¬ ∃ b, S.Models b) :
    ∃ rs : List (Rule α), rs.length ≤ xs.length + 1 ∧
      (∀ r ∈ rs, r ∈ S.rules) ∧ ¬ ∃ b, ∀ r ∈ rs, r.holds b := by
  have fail : S.solve xs = none := by
    cases eq : S.solve xs with
    | none => rfl
    | some b => exact (no ⟨_,sound eq⟩).elim
  have h := refutation cover List.countP_le_length fail
  obtain ⟨rs,bound,inc,contra⟩ := h.small cover det
  refine ⟨rs,Nat.le_trans bound (Nat.succ_le_succ List.countP_le_length),inc,?_⟩
  rintro ⟨b,ok⟩
  exact contra b (fun _ no => by contradiction) ok

end System

namespace Task
variable {p : Order} (D : Task p)

def passes (t : Terms p) (v : Point p) :=
  (D.write v (fun x => v.val (t x))).satisfies D.goals

/-- A set of Boolean rows excluding every tuple of scoped terms. -/
def Blocker (vs : List (Point p)) :=
  (∀ v ∈ vs, v.satisfies D.pre) ∧ ¬ ∃ t, D.Scoped t ∧ ∀ v ∈ vs, D.passes t v

theorem excludes {r : Reading} (live : r.Live D.pre) {vs : List (Point p)}
    (bad : D.Blocker vs) : ¬ D.Solvable r := by
  rintro ⟨t,sc,ok⟩
  exact bad.2 ⟨t,sc,fun v m => (D.local_iff live _).mpr ok v (bad.1 _ m)⟩

def bitsOf (t : Terms p) : Direction → Bits (Cell p)
  | .low => D.tabulate false t
  | .high => Bits.flip (D.tabulate false t)

private theorem source {q : Rule (Cell p)} (mem : q ∈ D.system.rules) :
    ∃ v, v.satisfies D.pre ∧
      ∀ t, D.Scoped t → D.passes t v → q.holds (D.tabulate false t) := by
  rcases List.mem_append.mp mem with link | goal
  · obtain ⟨a,ma,_⟩ := (mem_links ..).mp link
    obtain ⟨_,_,v,mv,_⟩ := (D.mem_cells _).mp ma
    exact ⟨v,D.admitted mv, fun _ sc _ =>
      (D.links_iff _).mpr (D.tabulate_coherent false sc) _ link⟩
  · obtain ⟨v,mv,goal⟩ := List.mem_flatMap.mp goal
    obtain ⟨e,me,rfl⟩ := List.mem_map.mp goal
    have same := D.restrict_same v false
    refine ⟨D.restrict v false,?_,fun t sc h => ?_⟩
    · rw [← Point.check_iff,(same.sub D.pre_covered).check,Point.check_iff]
      exact D.admitted mv
    have good := (D.same_result same (f := fun x => (D.restrict v false).val (t x))
      (fun x hx => (D.tabulate_at sc ((D.mem_active x).mp hx).1 false v).symm)).mp h
    simp only [requirement,Rule.holds,translation]
    exact good _ me

private theorem origin {d : Direction} {q : Rule (Cell p)} (mem : q ∈ (D.oriented d).rules) :
    ∃ v, v.satisfies D.pre ∧ ∀ t, D.Scoped t → D.passes t v → q.holds (D.bitsOf t d) := by
  cases d with
  | low => exact D.source mem
  | high =>
    obtain ⟨r,m,rfl⟩ := List.mem_map.mp mem
    obtain ⟨v,ok,good⟩ := D.source m
    exact ⟨v,ok,fun t sc h => (Rule.dual_iff ..).mpr (by simpa [bitsOf] using good t sc h)⟩

theorem collect_sources {d : Direction} {rs : List (Rule (Cell p))}
    (inc : ∀ q ∈ rs, q ∈ (D.oriented d).rules) :
    ∃ vs : List (Point p), vs.length = rs.length ∧ (∀ v ∈ vs, v.satisfies D.pre) ∧
      ∀ t, D.Scoped t → (∀ v ∈ vs, D.passes t v) → ∀ q ∈ rs, q.holds (D.bitsOf t d) := by
  induction rs with
  | nil => exact ⟨[],by simp⟩
  | cons q rs ih =>
    obtain ⟨mem,rest⟩ := List.forall_mem_cons.mp inc
    obtain ⟨v,ok,good⟩ := D.origin (d:=d) mem
    obtain ⟨vs,size,all,tail⟩ := ih rest
    refine ⟨v::vs,by simp [size],List.forall_mem_cons.mpr ⟨ok,all⟩,fun t sc h => ?_⟩
    obtain ⟨first,last⟩ := List.forall_mem_cons.mp h
    exact List.forall_mem_cons.mpr ⟨good _ sc first,tail _ sc last⟩

theorem oriented_cover (d : Direction) : (D.oriented d).Covered D.cells := by
    cases d
    · exact D.cover
    · exact D.dual_cover

theorem no_model {r : Reading} (bad : ¬ D.Solvable r) (d : Direction) :
    ¬∃ b, (D.oriented d).Models b := by
    rintro ⟨b,m⟩
    apply bad
    apply (D.table_iff r).mpr
    cases d with
    | low => exact .inr ⟨b,(D.system_iff _).mp m⟩
    | high => exact .inr ⟨_,(D.system_iff _).mp ((D.system.dual_iff _).mp m)⟩

/-- A failed Horn task has a small obstruction. The bound counts
    observable cells, independent of how many rows share each one. -/
theorem small_blocker {r : Reading} {d : Direction}
    (h : D.horn d) (bad : ¬ D.Solvable r) :
    ∃ vs : List (Point p), vs.length ≤ D.cells.length + 1 ∧ D.Blocker vs := by
  have det : (D.oriented d).Deterministic := by
    cases d
    · exact System.deterministic (D.horn_low h)
    · exact System.deterministic (D.horn_high h)
  obtain ⟨rs,le,inc,fail⟩ := System.small_core (D.oriented_cover d) det (D.no_model bad d)
  obtain ⟨vs,size,ok,all⟩ := D.collect_sources (d:=d) inc
  refine ⟨vs,size ▸ le,ok,?_⟩
  rintro ⟨t,sc,pass⟩
  exact fail ⟨_,all _ sc pass⟩

end Task
end InvarGenT.Lattice.Multi
