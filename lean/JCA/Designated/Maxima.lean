import JCA.Designated.Selection

namespace JCA.Designated.Seed
open Pattern Certificate
open Maximal (Public Above Incomparable)

variable {S I X : Type} {rank : S → Nat} {n : Nat}
    (U K : Mask n) (order : Comparison n) (T : Mask n) [DecidablePred T] (mode : Rule)
    (D C : I → System rank n) (pub : Comparison n) (priv : Mask n)

def IsMax (P : Public rank n) :=
  Admits U K order T mode D C pub priv P ∧ ∀ R, Admits U K order T mode D C pub priv R →
    Above R P → Above P R

structure Basis (P : Public rank n) {B : Type} (result : List (Matrix rank n B)) : Prop where
  sound : ∀ E ∈ result, LeadAnswer U K order T mode D C (reads pub priv) E ∧ Above (projects E) P
  dominates : ∀ R, Admits U K order T mode D C pub priv R → Above R P →
    ∃ E ∈ result, Above (projects E) R
  antichain : result.Pairwise fun E F => Incomparable (projects E) (projects F)

namespace Basis

variable {U K order T mode D C pub priv} {P : Public rank n}
    {B : Type} {result : List (Matrix rank n B)}
    (proof : Basis U K order T mode D C pub priv P result)
include proof

theorem unique {E F} (a : E ∈ result) (b : F ∈ result) (h : Above (projects E) (projects F)) :
    E = F :=
  Maximal.Front.unique (pool := result)
    ⟨fun _ m => m,fun e m => ⟨e,m,.refl _⟩,proof.antichain⟩ a b h

theorem maximal {E} (m : E ∈ result) : IsMax U K order T mode D C pub priv (projects E) := by
  obtain ⟨h,above⟩ := proof.sound E m
  refine ⟨⟨B,E,rfl,h⟩,?_⟩
  intro R ok higher
  obtain ⟨F,mem,inc⟩ := proof.dominates R ok (higher.trans above)
  rw [← proof.unique mem m (inc.trans higher)]
  exact inc

theorem exact_list (R : Public rank n) :
    (∃ E ∈ result, projects E = R) ↔ IsMax U K order T mode D C pub priv R ∧ Above R P := by
  constructor
  · rintro ⟨E,m,rfl⟩
    exact ⟨proof.maximal m,(proof.sound E m).2⟩
  · rintro ⟨h,above⟩
    obtain ⟨E,m,inc⟩ := proof.dominates _ h.1 above
    exact ⟨E,m,inc.eq (h.2 _ (proof.maximal m).1 inc)⟩

theorem inhabited :
    result ≠ [] ↔ ∃ R, Admits U K order T mode D C pub priv R ∧ Above R P := by
  constructor
  · intro yes
    obtain ⟨E,m⟩ := List.exists_mem_of_ne_nil _ yes
    exact ⟨_,(proof.maximal m).1,(proof.sound _ m).2⟩
  · rintro ⟨R,h,b⟩
    obtain ⟨_,m,_⟩ := proof.dominates R h b
    exact List.ne_nil_of_mem m

end Basis

variable [DecidableEq S] [DecidableEq X]
    [DecidablePred U] [DecidablePred K] [DecidableRel order] [DecidableRel pub]
    [DecidablePred priv] (rows : List I) (a : Tree rank) (Q : Maximal.Tuple rank n X)
    (packing : Packing rank)

/-- One representative of each globally maximal projection above Q. -/
def maximize :=
  Maximal.frontier (fun E F => (Maximal.witnesses a E F).isSome)
    (pool U K order T mode D C pub priv rows a Q packing)

theorem maxima (A : Alphabet rank) (all : ∀ i, i ∈ rows) :
    Basis U K order T mode D C pub priv (inst Q)
      (maximize U K order T mode D C pub priv rows a Q packing) := by
  have front := Maximal.frontier_spec _ (Maximal.witnesses_correct A a)
    (pool U K order T mode D C pub priv rows a Q packing)
  refine ⟨fun E m => pool_sound _ _ _ _ _ _ _ _ _ _ _ _ _ A all (front.from_pool E m),
    ?_,front.antichain⟩
  intro R ok higher
  obtain ⟨E,m,rfl⟩ := pool_complete _ _ _ _ _ _ _ _ _ _ _ Q packing A all ok higher
  exact front.dominates E m

theorem all_maxima (A : Alphabet rank) (all : ∀ i, i ∈ rows) (P : Public rank n) :
    (∃ E ∈ maximize U K order T mode D C pub priv rows a Q packing, projects E = P) ↔
      IsMax U K order T mode D C pub priv P ∧ Above P (inst Q) :=
  (maxima _ _ _ _ _ _ _ _ _ _ _ _ _ A all).exact_list P

end JCA.Designated.Seed
