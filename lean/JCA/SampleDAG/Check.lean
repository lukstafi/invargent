import JCA.SampleDAG.Match

namespace JCA.SampleDAG
open LinearExamples
open DAG (Mask Problem universal)

variable {S X : Type} {rank : S → Nat} {n m k w : Nat}

/-- A sample has its own namespace. One blank slot per written node
    suffices even if every coordinate consists of a different blank. -/
structure Sample (rank : S → Nat) (n : Nat) where
  size : Nat
  data : Scheme rank n size size

def Sample.Represents (E : Sample rank n) (e : Fin n → Pattern rank X) :=
  ∃ t, E.data.Realizes t ∧ inst t = inst e

def Sample.Fits (E : Sample rank n) (P : Tuple rank n m) :=
  ∃ t, E.data.Realizes t ∧ ∃ v, inst P v ∧ inst t v

variable [DecidableEq S] {B : Scheme rank n m k} {Q : Problem rank n w}
    {P : Tuple rank n m} {D C : Constraint rank (Fin n)} {E : Sample rank n}

def check (u : Mask n) (Q : Problem rank n w) (rows : List (Sample rank n))
    (B : Scheme rank n m k) :=
  (B.fresh u && implication Q B) && rows.all fun row => matchesRow B row.data

theorem fits_iff (A : Alphabet rank) (sol : B.Realizes P) :
    matchesRow B E.data ↔ E.Fits P := by
  constructor
  · intro h
    have ord := matchesRow_ordered A h
    have rep : E.data.Realizes (fun i => ord.expand (E.data.roots.get i)) :=
      ⟨_,ord.denotes,fun _ => rfl⟩
    exact ⟨_,rep,(matchesRow_iff A sol rep).mp h⟩
  · rintro ⟨_,rep,cov⟩
    exact (matchesRow_iff A sol rep).mpr cov

theorem check_ordered (A : Alphabet rank) {u : Mask n} {rows : List (Sample rank n)}
    (h : check u Q rows B) : (DAG.graph Q.nodes).Ordered ∧ (DAG.graph B.nodes).Ordered :=
  implication_ordered A ((Bool.and_eq_true ..).mp ((Bool.and_eq_true ..).mp h).1).2

/-- On arbitrary typed tables, acceptance forces every table to denote
    finite terms. This includes nodes unreachable from any root. -/
theorem check_raw (A : Alphabet rank) (u : Mask n) (Q : Problem rank n w)
    (rows : List (Sample rank n)) (B : Scheme rank n m k) :
    check u Q rows B ↔ ∃ D C P, Q.Represents D C ∧ B.Realizes P ∧
      Fresh (universal u) P ∧ Checks D C P ∧ ∀ E ∈ rows, E.Fits P := by
  constructor
  · intro h
    obtain ⟨a,b⟩ := check_ordered A h
    have rep : Q.Represents (DAG.readEdges a.expand Q.assumptions)
        (DAG.readEdges a.expand Q.goals) := ⟨_,a.denotes,rfl,rfl⟩
    have sol : B.Realizes (fun i => b.expand (B.roots.get i)) := ⟨_,b.denotes,fun _ => rfl⟩
    rw [check,Bool.and_eq_true,Bool.and_eq_true,B.fresh_iff u sol A.base,
      implication_iff A rep sol,List.all_eq_true] at h
    exact ⟨_,_,_,rep,sol,h.1.1,h.1.2,fun _ mem => (fits_iff A sol).mp (h.2 _ mem)⟩
  · rintro ⟨_,_,_,rep,sol,fr,ok,cov⟩
    rw [check,Bool.and_eq_true,Bool.and_eq_true,B.fresh_iff u sol A.base,
      implication_iff A rep sol,List.all_eq_true]
    exact ⟨⟨fr,ok⟩,fun _ mem => (fits_iff A sol).mpr (cov _ mem)⟩

/-- Exact even for nonlinear examples. Linearity enters only when
    bounding how many gates a complete search must allow. -/
theorem check_iff (A : Alphabet rank) (u : Mask n) (rep : Q.Represents D C)
    (sol : B.Realizes P) (encode : (Fin n → Pattern rank X) → Sample rank n)
    (ok : ∀ e, (encode e).Represents e) (es : Samples rank (Fin n) X) :
    check u Q (es.map encode) B ↔ Fresh (universal u) P ∧ Checks D C P ∧ LinearExamples.Covers es (inst P) := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true,B.fresh_iff u sol A.base,
    implication_iff A rep sol,List.all_eq_true,List.forall_mem_map,and_assoc]
  apply and_congr_right'
  apply and_congr_right'
  apply forall_congr'
  intro e
  obtain ⟨t,h,eq⟩ := ok e
  rw [matchesRow_iff A sol h,eq]

end JCA.SampleDAG
