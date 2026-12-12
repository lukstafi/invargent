import JCA.DAG.Splice

namespace JCA.DAG
open Certificate
variable {S I : Type} {rank : S → Nat} {n m k : Nat}

theorem read_iff (t : I → Term rank n) (D : Edges I) (η : Inputs rank n) :
    Holds (readEdges t D) η ↔ Satisfied D (fun i => (t i).eval η) := by
  simp only [readEdges,Holds,Satisfied,List.forall_mem_map]

variable [DecidableEq S]

theorem verify_read (A : Alphabet rank) [DecidableEq I] (G : Graph rank (Fin n) I)
    {t : I → Term rank n} (rep : G.Denotes t) (D C : Edges I) :
    G.verify D C ↔ ∃ μ, MGU (readEdges t D) μ ∧ Unifies (readEdges t C) μ := by
  rw [Graph.verify_iff G A,← check_iff A]
  constructor
  · rintro ⟨⟨η,v,h⟩,f⟩
    refine ⟨⟨η,(read_iff ..).mpr ?_⟩,?_⟩
    · rw [← h.gates.unique (rep.assigns η)]
      exact h.active
    · intro ρ active
      exact (read_iff ..).mpr (f _ _ ⟨rep.assigns ρ,(read_iff ..).mp active⟩)
  · rintro ⟨⟨η,h⟩,f⟩
    refine ⟨⟨η,_,rep.assigns η,(read_iff ..).mp h⟩,?_⟩
    intro ρ v sat
    have ok := sat.active
    rw [sat.gates.unique (rep.assigns ρ)] at ok ⊢
    exact (read_iff ..).mp (f ρ ((read_iff ..).mpr ok))

/-- Complete checker on finite arrays. Cyclic tables cannot pass.
    The combined consistency test inspects every node, even an unused one. -/
def check (u : Mask n) (P : Problem rank n m) (B : Plan rank n k) : Bool :=
  B.scope u && (join P B).verify (left k P.assumptions) (left k P.goals)

variable {P : Problem rank n m} {B : Plan rank n k} {b : Bodies rank n}
    {D C : Constraint rank (Fin n)}

theorem check_iff_of_realizes (A : Alphabet rank) (u : Mask n)
    (dp : P.Represents D C) (db : B.Realizes b) :
    check u P B ↔ Strategy (universal u) b ∧ Checks D C b := by
  rw [check,Bool.and_eq_true,B.scope_iff u db A.base]
  obtain ⟨t,tp,rfl,rfl⟩ := dp
  obtain ⟨s,sb,roots⟩ := db
  rw [verify_read A _ (joined tp sb roots),read_left,read_left]
  rfl

theorem accepted (A : Alphabet rank) {u : Mask n} (ok : check u P B) :
    (graph P.nodes).Ordered ∧ (graph B.nodes).Ordered :=
  ordered (((join P B).verify_iff A _ _).mp ((Bool.and_eq_true ..).mp ok).2).1

theorem check_raw (A : Alphabet rank) (u : Mask n) (P : Problem rank n m) (B : Plan rank n k) :
    check u P B ↔ ∃ D C b, P.Represents D C ∧ B.Realizes b ∧
      Strategy (universal u) b ∧ Checks D C b := by
  constructor
  · intro ok
    obtain ⟨l,r⟩ := accepted A ok
    have dp : P.Represents (readEdges l.expand P.assumptions) (readEdges l.expand P.goals) :=
      ⟨_,l.denotes,rfl,rfl⟩
    have db : B.Realizes (fun x => r.expand (B.roots.get x)) := ⟨_,r.denotes,fun _ => rfl⟩
    exact ⟨_,_,_,dp,db,(check_iff_of_realizes A u dp db).mp ok⟩
  · rintro ⟨_,_,_,dp,db,h⟩
    exact (check_iff_of_realizes A u dp db).mpr h

theorem check_sound (A : Alphabet rank) {u : Mask n}
    (dp : P.Represents D C) (ok : check u P B) :
    HasPrefixAnswer (universal u) (fun _ : Unit => D) (fun _ => C) := by
  have r := (accepted A ok).2
  have db : B.Realizes (fun x => r.expand (B.roots.get x)) := ⟨_,r.denotes,fun _ => rfl⟩
  exact (term_strategy _ A _ _).mpr ⟨_,(check_iff_of_realizes A u dp db).mp ok⟩

end JCA.DAG
