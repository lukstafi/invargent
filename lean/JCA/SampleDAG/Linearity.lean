import JCA.SampleDAG.Encode

namespace JCA.SampleDAG
open Pattern LinearExamples
open Certificate (names)

variable {S X : Type} {rank : S → Nat} {n : Nat}

private theorem mem_blanks (ts : List (Pattern rank X)) (x : X) :
    x ∈ ts.filterMap blank ↔ hole x ∈ ts := by
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨p,mem,h⟩
    cases p with
    | hole y => exact (Option.some.inj h : y = x) ▸ mem
    | node => contradiction
  · exact fun mem => ⟨_,mem,rfl⟩

private theorem unique_positions (ts : List (Pattern rank X)) :
    (ts.filterMap blank).Nodup ↔
      ∀ x (i j : Fin ts.length), ts.get i = hole x → ts.get j = hole x → i = j := by
  induction ts with
  | nil =>
    constructor
    · intro _ _ i; exact Fin.elim0 i
    · simp
  | cons p ts ih =>
    constructor
    · intro nd x i j a b
      have tail : (ts.filterMap blank).Nodup := by
        cases p with
        | hole => exact (List.nodup_cons.mp nd).2
        | node => exact nd
      have disj : p = hole x → hole x ∈ ts → False := by
        rintro rfl h
        exact (List.nodup_cons.mp nd).1 ((mem_blanks ts x).mpr h)
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => rfl
        | succ j => exact (disj a (List.mem_iff_get.mpr ⟨j,b⟩)).elim
      | succ i =>
        cases j using Fin.cases with
        | zero => exact (disj b (List.mem_iff_get.mpr ⟨i,a⟩)).elim
        | succ j => exact congrArg Fin.succ ((ih.mp tail) x i j a b)
    · intro h
      have tail : (ts.filterMap blank).Nodup := ih.mpr fun x i j a b =>
        Fin.succ_inj.mp (h x i.succ j.succ a b)
      cases p with
      | node => exact tail
      | hole x =>
        apply List.nodup_cons.mpr
        refine ⟨fun m => ?_,tail⟩
        obtain ⟨i,e⟩ := List.mem_iff_get.mp ((mem_blanks ts x).mp m)
        exact Fin.succ_ne_zero i (h x i.succ ⟨0,Nat.succ_pos _⟩ e rfl)

/-- Check blank labels at all positions, including duplicate subtrees
    whose roots are not used. This test is for written sample tables. -/
def Sample.linear (E : Sample rank n) :=
  (DAG.Space.fin E.size).list.all fun i => ownName i ((DAG.graph E.data.nodes).read i)

def independent (rows : List (Sample rank n)) := rows.all Sample.linear

variable [DecidableEq S] [DecidableEq X]
attribute [local instance] Decision.termEq

theorem linear_encode (e : Fin n → Pattern rank X) :
    (encode e).linear ↔ Restricted.Linear (names n) e := by
  have vars : ((catalog e).filterMap blank) =
      (names n).flatMap (fun i => (e i).vars) := by
    simp only [catalog,List.filterMap_flatMap,blank_pieces]
  rw [Restricted.Linear,← vars,unique_positions,Sample.linear,DAG.Space.all]
  constructor
  · intro test x i j a b
    have mem : hole x ∈ catalog e := List.mem_iff_get.mpr ⟨i,a⟩
    exact ((ownName_encode e i).mp (test i) x mem a).symm.trans
      ((ownName_encode e j).mp (test j) x mem b)
  · intro uniq i
    apply (ownName_encode e i).mpr
    intro x mem h
    exact uniq x _ i (DAG.get_number ..) h

theorem independent_encode (es : Samples rank (Fin n) X) :
    independent (es.map encode) ↔ Independent (names n) es := by
  simp only [independent,List.all_eq_true,List.forall_mem_map,linear_encode,Independent]

end JCA.SampleDAG
