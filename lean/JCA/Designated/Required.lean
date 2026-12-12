import JCA.Designated.Maxima
import JCA.Maximal.Several

namespace JCA.Designated.Seed
open Pattern
open Maximal (Public Above Candidate)

variable {S I : Type} {rank : S → Nat} {n : Nat}
    (U K : Mask n) (order : Comparison n) (T : Mask n) [DecidablePred T] (mode : Rule)
    (D C : I → System rank n) (pub : Comparison n) (priv : Mask n)

theorem pattern (a : Tree rank) {P} (h : Admits U K order T mode D C pub priv P) :
    ∃ (B : Type) (Q : Maximal.Tuple rank n B), P = inst Q := by
  obtain ⟨B,E,rfl,_,v,_⟩ := h
  obtain ⟨g,sat⟩ := free_inputs U T _ E a v (fun _ => a)
  obtain ⟨Q,h⟩ := presents_of_sat (E := E) (g := g) ⟨_,sat⟩
  exact ⟨_,Q,h.eq⟩

variable [DecidableEq S] (first : Candidate rank n) (others : List (Candidate rank n))

theorem several (A : Alphabet rank) {P} (h : Admits U K order T mode D C pub priv P) :
    Above P (inst (Maximal.combine first others)) ↔
      ∀ Q ∈ first :: others, Above P (inst Q) := by
  obtain ⟨_,Q,rfl⟩ := pattern _ _ _ _ _ _ _ _ _ A.base h
  exact Maximal.combine_iff A Q first others

variable [DecidablePred U] [DecidablePred K] [DecidableRel order]
    [DecidableRel pub] [DecidablePred priv] (rows : List I) (a : Tree rank)
    (packing : Certificate.Packing rank)

def common := maximize U K order T mode D C pub priv rows a (Maximal.combine first others) packing

theorem common_iff (A : Alphabet rank) (all : ∀ i, i ∈ rows) (P : Public rank n) :
    (∃ E ∈ common U K order T mode D C pub priv first others rows a packing, projects E = P) ↔
      IsMax U K order T mode D C pub priv P ∧ ∀ Q ∈ first :: others, Above P (inst Q) := by
  rw [common,all_maxima _ _ _ _ _ _ _ _ _ _ _ _ _ A all]
  exact and_congr_right fun h => several _ _ _ _ _ _ _ _ _ first others A h.1

theorem nonempty_iff (A : Alphabet rank) (all : ∀ i, i ∈ rows) :
    common U K order T mode D C pub priv first others rows a packing ≠ [] ↔
      ∃ P, Admits U K order T mode D C pub priv P ∧ ∀ Q ∈ first :: others, Above P (inst Q) := by
  rw [common,(maxima _ _ _ _ _ _ _ _ _ _ _ _ _ A all).inhabited]
  exact exists_congr fun P =>
    and_congr_right fun h => several _ _ _ _ _ _ _ _ _ first others A h

/-- The ground examples need not activate any premise. Ordinary
    activation witnesses may be different in every implication. -/
theorem examples_iff (A : Alphabet rank) (all : ∀ i, i ∈ rows)
    (g : Fin n → Tree rank) (gs : List (Fin n → Tree rank)) :
    common U K order T mode D C pub priv (Maximal.ground g)
      (gs.map Maximal.ground) rows a packing ≠ [] ↔
      ∃ P, Admits U K order T mode D C pub priv P ∧ ∀ t ∈ g :: gs, P t := by
  rw [nonempty_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ A all]
  simp only [List.forall_mem_cons,List.forall_mem_map,Maximal.ground_iff a]

end JCA.Designated.Seed
