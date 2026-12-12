import JCA.Maximal.Normalize
import JCA.Maximal.Equations
import JCA.Maximal.UniformMax

namespace JCA.Maximal
open Pattern

variable {S I : Type} {rank : S → Nat} {n : Nat} [DecidableEq S]
    (U : Fin n → Prop) [DecidablePred U] (rows : List I)
    (D C : I → Constraint rank (Fin n)) (base : Tree rank)
    (first : Candidate rank n) (others : List (Candidate rank n))

def several := extend U rows D C base (combine first others)

omit [DecidablePred U] in
theorem combined (A : Alphabet rank) {R : Public rank n} (ok : Admissible U D C R) :
    Above R (inst (combine first others)) ↔ ∀ P ∈ first :: others, Above R (inst P) := by
  obtain ⟨_,Q,rfl⟩ := ok.pattern A
  exact combine_iff A Q first others

theorem several_iff (A : Alphabet rank) (all : ∀ i, i ∈ rows) (R : Public rank n) :
    (∃ E ∈ several U rows D C base first others, projects E = R) ↔
      IsMax U D C R ∧ ∀ P ∈ first :: others, Above R (inst P) := by
  rw [several,(extensions U rows D C base A all _).exact_list]
  exact and_congr_right fun h => combined U D C first others A h.1

theorem several_nonempty (A : Alphabet rank) (all : ∀ i, i ∈ rows) :
    several U rows D C base first others ≠ [] ↔
      ∃ R, Admissible U D C R ∧ ∀ P ∈ first :: others, Above R (inst P) := by
  have cert := extensions U rows D C base A all (combine first others)
  constructor
  · intro ne
    obtain ⟨E,m⟩ := List.exists_mem_of_ne_nil _ ne
    obtain ⟨ok,inc⟩ := cert.sound E m
    exact ⟨_,ok,(combined U D C first others A ok).mp inc⟩
  · rintro ⟨R,ok,inc⟩
    obtain ⟨_,mem,_⟩ := cert.covers_all _ ok ((combined U D C first others A ok).mpr inc)
    exact List.ne_nil_of_mem mem

theorem several_uniform (A : Alphabet rank) (all : ∀ i, i ∈ rows) (R : Public rank n) :
    (∃ E ∈ Uniform.extend U rows D C base (combine first others), projects E = R) ↔
      Uniform.IsMax U D C R ∧ ∀ P ∈ first :: others, Above R (inst P) := by
  rw [(Uniform.extensions U rows D C base _ A all).exact_list]
  exact and_congr_right fun h => combined U D C first others A (Uniform.ordinary h.1)

def ground (g : Fin n → Tree rank) : Candidate rank n := fun i => lift (g i)

include base in
omit [DecidableEq S] in
theorem ground_iff (R : Public rank n) (g : Fin n → Tree rank) :
    Above R (inst (ground g)) ↔ R g := by
  constructor
  · exact fun h => h g ⟨fun _ => base,fun _ => (eval_lift ..).symm⟩
  · rintro h t ⟨θ,e⟩
    have eq : t = g := funext fun i => (e i).trans (eval_lift ..)
    rwa [eq]

theorem examples_iff (A : Alphabet rank) (all : ∀ i, i ∈ rows)
    (g : Fin n → Tree rank) (gs : List (Fin n → Tree rank)) :
    several U rows D C base (ground g) (gs.map ground) ≠ [] ↔
      ∃ R, Admissible U D C R ∧ ∀ t ∈ g :: gs, R t := by
  rw [several_nonempty U rows D C base _ _ A all]
  simp only [List.forall_mem_cons,List.forall_mem_map,ground_iff base]

end JCA.Maximal
