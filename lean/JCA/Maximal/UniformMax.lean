import JCA.Maximal.Activation

namespace JCA.Maximal.Uniform
open Pattern

variable {S X Y I : Type} {rank : S → Nat} {n : Nat}

structure Solutions (U : Fin n → Prop) (D C : I → Constraint rank (Fin n))
    (seed : Public rank n) (result : List (Presentation rank n)) : Prop where
  sound : ∀ E ∈ result, Success U D C E ∧ IsMax U D C (projects E) ∧ Above (projects E) seed
  complete : ∀ R, Accepted U D C R → Above R seed → ∃ E ∈ result, Above (projects E) R
  antichain : result.Pairwise fun E F => Incomparable (projects E) (projects F)

theorem Solutions.exact_list {U : Fin n → Prop} {D C : I → Constraint rank (Fin n)}
    {seed result} (b : Solutions U D C seed result) (R : Public rank n) :
    (∃ E ∈ result, projects E = R) ↔ IsMax U D C R ∧ Above R seed := by
  constructor
  · rintro ⟨E,m,rfl⟩; exact (b.sound E m).2
  · rintro ⟨top,above⟩
    obtain ⟨E,m,h⟩ := b.complete R top.1 above
    exact ⟨E,m,h.eq (top.2 _ (b.sound E m).2.1.1 h)⟩

variable (U : Fin n → Prop) [DecidablePred U] [DecidableEq S] (rows : List I)
    (D C : I → Constraint rank (Fin n)) (base : Tree rank)
    [DecidableEq X] (Q : Tuple rank n X)

def pool :=
  (prunings Q).filter fun P => covers base P Q && accepts U rows D C P

def extend : List (Presentation rank n) :=
  (frontier (covers base) (pool U rows D C base Q)).map emit

theorem extensions (A : Alphabet rank) (all : ∀ i, i ∈ rows) :
    Solutions U D C (inst Q) (extend U rows D C base Q) := by
  let ps := pool U rows D C base Q
  have front := frontier_spec _ (covers_iff (X := Nat) (Y := Nat) A base) ps
  have sound (P) (m : P ∈ ps) : Accepted U D C (inst P) ∧ Above (inst P) (inst Q) := by
    have test := (List.mem_filter.mp m).2
    rw [Bool.and_eq_true,covers_iff A,accepts_iff U rows D C A all] at test
    exact test.symm
  have complete (R) (ok : Accepted U D C R) (h : Above R (inst Q)) :
      ∃ P ∈ ps, inst P = R := by
    obtain ⟨_,p,rfl⟩ := (ordinary ok).pattern A
    obtain ⟨P,m,same⟩ := prune_complete A p Q h
    refine ⟨P,List.mem_filter.mpr ⟨m,?_⟩,same⟩
    rw [Bool.and_eq_true,covers_iff A,accepts_iff U rows D C A all,same]
    exact ⟨h,ok⟩
  constructor
  · intro E m
    obtain ⟨P,mp,rfl⟩ := List.mem_map.mp m
    obtain ⟨ok,above⟩ := sound P (front.from_pool _ mp)
    rw [projects_emit]
    refine ⟨(canonical P A).mp ok,⟨ok,?_⟩,above⟩
    intro R valid larger
    obtain ⟨T,t,rfl⟩ := complete _ valid (larger.trans above)
    exact front.maximal mp t larger
  · intro R ok above
    obtain ⟨T,t,rfl⟩ := complete _ ok above
    obtain ⟨P,m,h⟩ := front.dominates T t
    exact ⟨_,List.mem_map.mpr ⟨P,m,rfl⟩,by rw [projects_emit]; exact h⟩
  · rw [extend,List.pairwise_map]
    exact front.antichain.imp (fun {_ _} h => by rw [projects_emit,projects_emit]; exact h)

variable (seed : Constraint rank (Fin n ⊕ X))

def maximize : Option (List (Presentation rank n)) :=
  (Decision.unify seed).map (fun μ => extend U rows D C base (public μ))

theorem maximize_spec (A : Alphabet rank) (all : ∀ i, i ∈ rows)
    {result} (run : maximize U rows D C base seed = some result) :
    Solutions U D C (projects seed) result := by
  obtain ⟨μ,eq,rfl⟩ := Option.map_eq_some'.mp run
  rw [projects_mgu (Decision.unify_mgu eq)]
  exact extensions U rows D C base _ A all

theorem successful (A : Alphabet rank) (all : ∀ i, i ∈ rows)
    (ok : Success U D C seed) :
    ∃ result, maximize U rows D C base seed = some result ∧ result ≠ [] ∧
      Solutions U D C (projects seed) result := by
  obtain ⟨_,_,win⟩ := ok.1 (fun _ => base)
  have sat := (Decision.unify_iff base seed).mpr ⟨_,win (fun _ => base)⟩
  obtain ⟨μ,eq⟩ := Option.isSome_iff_exists.mp sat
  have run : maximize U rows D C base seed = some (extend U rows D C base (public μ)) :=
    by rw [maximize,eq]; rfl
  have proof := maximize_spec U rows D C base seed A all run
  obtain ⟨E,m,_⟩ := proof.complete _ ⟨X,seed,rfl,ok⟩ (.refl _)
  exact ⟨_,run,fun h => by rw [h] at m; contradiction,proof⟩

end JCA.Maximal.Uniform
