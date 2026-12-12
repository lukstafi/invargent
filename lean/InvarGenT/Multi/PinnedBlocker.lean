import InvarGenT.Multi.Blocker

namespace InvarGenT.Lattice.Multi

namespace System
variable {α : Type} [DecidableEq α] {S : System α} {xs pins : List α}

private theorem unpin {rs : List (Rule α)} {a : Bits α}
    (inc : ∀ r ∈ rs, r ∈ (S.pin pins a).rules) :
    ∃ qs : List (Rule α), qs.length = rs.length ∧ (∀ q ∈ qs, q ∈ S.rules) ∧
      ∀ b, (∀ q ∈ qs, q.holds (Bits.overlay pins a b)) → ∀ r ∈ rs, r.holds b := by
  induction rs with
  | nil => exact ⟨[],by simp⟩
  | cons r rs ih =>
    obtain ⟨m,tail⟩ := List.forall_mem_cons.mp inc
    obtain ⟨q,mq,rfl⟩ := List.mem_map.mp m
    obtain ⟨qs,size,ok,rest⟩ := ih tail
    refine ⟨q::qs,by simp [size],List.forall_mem_cons.mpr ⟨mq,ok⟩,fun b h => ?_⟩
    obtain ⟨first,last⟩ := List.forall_mem_cons.mp h
    exact List.forall_mem_cons.mpr
      ⟨by simpa only [Rule.holds,Circuit.pin_read] using first, rest b last⟩

theorem pinned_core (cover : S.Covered xs) (hit : Hits pins S.graph)
    (no : ¬ ∃ b, S.Models b) :
    ∃ qs : List (Rule α), qs.length ≤ 2^pins.length * ((residual xs pins).length + 1) ∧
      (∀ q ∈ qs, q ∈ S.rules) ∧ ¬ ∃ b, ∀ q ∈ qs, q.holds b := by
  have gather (choices : List (Bits α)) :
      ∃ qs : List (Rule α), qs.length ≤ choices.length * ((residual xs pins).length + 1) ∧
        (∀ q ∈ qs, q ∈ S.rules) ∧
        ∀ a ∈ choices, ∀ b, (∀ q ∈ qs, q.holds (Bits.overlay pins a b)) → False := by
    induction choices with
    | nil => exact ⟨[],by simp⟩
    | cons a choices ih =>
      have failed : ¬∃ b, (S.pin pins a).Models b :=
        fun ⟨_,win⟩ => no ⟨_, (S.pin_iff ..).mp win⟩
      obtain ⟨rs,small,inc,miss⟩ := small_core (S.pin_covered cover pins a)
        (deterministic ((S.horn_iff_hits ..).mpr hit)) failed
      obtain ⟨qs,size,sub,restrict⟩ := unpin inc
      obtain ⟨tail,bound,other,rest⟩ := ih
      refine ⟨qs++tail,?_,List.forall_mem_append.mpr ⟨sub,other⟩,fun x m b h => ?_⟩
      · rw [List.length_append,List.length_cons,Nat.succ_mul]
        omega
      · rcases List.mem_cons.mp m with rfl | m
        · exact miss ⟨b,restrict b (List.forall_mem_append.mp h).1⟩
        · exact rest _ m b (List.forall_mem_append.mp h).2
  obtain ⟨qs,bound,inc,all⟩ := gather (Bits.choices pins)
  rw [Bits.choices_length] at bound
  refine ⟨qs,bound,inc,?_⟩
  rintro ⟨b,h⟩
  obtain ⟨a,m,eq⟩ := Bits.choices_cover pins b
  exact all a m b (by rwa [eq])

theorem all_pinned (cover : S.Covered xs) : Hits xs S.graph := by
  rw [← S.horn_iff_hits xs (fun _ => false)]
  simp only [horn,pin,List.all_eq_true,List.forall_mem_map,decide_eq_true_eq]
  intro r mr
  rw [(Circuit.pin_zero ..).mpr (cover r mr)]
  decide

end System

namespace Task
variable {p : Order} (D : Task p)

/-- One Horn proof per assignment to the pinned cells. -/
theorem pinned_blocker {r : Reading} {q : Plan p}
    (valid : D.Valid q) (bad : ¬ D.Solvable r) :
    ∃ vs : List (Point p), vs.length ≤
      2^q.2.length * ((System.residual D.cells q.2).length + 1) ∧ D.Blocker vs := by
  obtain ⟨rs,le,inc,fail⟩ := System.pinned_core (D.oriented_cover q.1)
    ((D.valid_iff _).mp valid) (D.no_model bad q.1)
  obtain ⟨vs,size,ok,all⟩ := D.collect_sources (d:=q.1) inc
  refine ⟨vs,size ▸ le,ok,?_⟩
  rintro ⟨t,sc,pass⟩
  exact fail ⟨_,all _ sc pass⟩

/-- Without a width restriction at most one bad row per table suffices. -/
theorem blocker_iff (r : Reading) : ¬ D.Solvable r ↔
    r.Live D.pre ∧ ∃ vs : List (Point p), vs.length ≤ 2^D.cells.length ∧ D.Blocker vs := by
  constructor
  · intro no
    have plan : D.Valid (.low,D.cells) := (D.valid_iff _).mpr (System.all_pinned D.cover)
    have empty : System.residual D.cells D.cells = [] := by
      simp [System.residual,List.filter_eq_nil_iff]
    refine ⟨((D.refuted_iff _).mp no).1,?_⟩
    simpa only [empty,List.length_nil,Nat.zero_add,Nat.mul_one] using D.pinned_blocker plan no
  · rintro ⟨live,_,_,bad⟩
    exact D.excludes live bad

end Task
end InvarGenT.Lattice.Multi
