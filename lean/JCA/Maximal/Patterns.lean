import JCA.Maximal.Prune
import JCA.Maximal.Front
import JCA.Decision.Finite

namespace JCA.Maximal
open Pattern Certificate
variable {S I X Y T : Type} {rank : S → Nat} {n : Nat}

/-- A finite antichain of admissible answers, each above the seed.
    Every admissible extension is below a member. -/
structure Basis (U : Fin n → Prop) (D C : I → Constraint rank (Fin n))
    (seed : Public rank n) (view : T → Public rank n) (result : List T) : Prop where
  sound : ∀ p ∈ result, Admissible U D C (view p) ∧ Above (view p) seed
  covers_all : ∀ R, Admissible U D C R → Above R seed → ∃ p ∈ result, Above (view p) R
  antichain : result.Pairwise fun p q => Incomparable (view p) (view q)

namespace Basis
variable {U : Fin n → Prop} {D C : I → Constraint rank (Fin n)}
  {seed : Public rank n} {view : T → Public rank n} {result : List T}
  (b : Basis U D C seed view result)
include b

theorem unique {p q} (hp : p ∈ result) (hq : q ∈ result)
    (above : Above (view p) (view q)) : p = q :=
  Front.unique (pool := result) ⟨fun _ h => h,fun r m => ⟨r,m,.refl _⟩,b.antichain⟩ hp hq above

theorem maximal {p} (hp : p ∈ result) : IsMax U D C (view p) := by
  obtain ⟨good,above⟩ := b.sound p hp
  refine ⟨good,?_⟩
  intro R ok larger
  obtain ⟨q,m,h⟩ := b.covers_all R ok (larger.trans above)
  rw [← b.unique m hp (h.trans larger)]
  exact h

/-- Maximality here is global, even against presentations using an
    entirely different auxiliary alphabet. -/
theorem exact_list (R : Public rank n) :
    (∃ p ∈ result, view p = R) ↔ IsMax U D C R ∧ Above R seed := by
  constructor
  · rintro ⟨p,h,rfl⟩
    exact ⟨b.maximal h,(b.sound p h).2⟩
  · rintro ⟨maximal,above⟩
    obtain ⟨p,m,h⟩ := b.covers_all _ maximal.1 above
    exact ⟨p,m,h.eq (maximal.2 _ (b.sound p m).1 h)⟩

theorem nonempty (good : Admissible U D C seed) : result ≠ [] := by
  obtain ⟨_,m,_⟩ := b.covers_all _ good (.refl _)
  rintro eq
  rw [eq] at m
  contradiction

theorem map (f : T → Y) (observe : Y → Public rank n)
    (same : ∀ p ∈ result, observe (f p) = view p) :
    Basis U D C seed observe (result.map f) := by
  constructor
  · intro y m
    obtain ⟨p,mem,rfl⟩ := List.mem_map.mp m
    rw [same p mem]
    exact b.sound p mem
  · intro R ok above
    obtain ⟨p,m,h⟩ := b.covers_all R ok above
    exact ⟨_,List.mem_map.mpr ⟨p,m,rfl⟩,by rw [same p m]; exact h⟩
  · rw [List.pairwise_map]
    exact b.antichain.imp_of_mem (fun {p q} hp hq h => by rw [same p hp,same q hq]; exact h)

end Basis

variable (U : Fin n → Prop) [DecidablePred U] [DecidableEq S] (rows : List I)
    (D C : I → Constraint rank (Fin n))

def accepts [DecidableEq X] (P : Tuple rank n X) : Bool :=
  Decision.Finite.scope U P && rows.all fun i =>
    Decision.check ((D i).map (Eqn.map P)) ((C i).map (Eqn.map P))

theorem accepts_iff (A : Alphabet rank) (all : ∀ i, i ∈ rows)
    [DecidableEq X] (P : Tuple rank n X) :
    accepts U rows D C P = true ↔ Admissible U D C (inst P) := by
  rw [accepts,Bool.and_eq_true,Decision.Finite.scope_iff,List.all_eq_true,admissible_iff A]
  refine and_congr Iff.rfl ⟨?_,?_⟩
  · exact fun ok i => (checks_iff A _ _ _).mp
      ((check_iff A).mp ((Decision.check_correct A _ _).mp (ok i (all i))))
  · exact fun h i _ => (Decision.check_correct A _ _).mpr
      ((check_iff A).mpr ((checks_iff A _ _ _).mpr (h i)))

variable [DecidableEq Y] (base : Tree rank) (Q : Tuple rank n Y)

def pool : List (Candidate rank n) :=
  (prunings Q).filter fun P => covers base P Q && accepts U rows D C P

def patterns := frontier (covers base) (pool U rows D C base Q)

theorem pool_sound (A : Alphabet rank) (all : ∀ i, i ∈ rows)
    (P : Candidate rank n) (mem : P ∈ pool U rows D C base Q) :
    Admissible U D C (inst P) ∧ Above (inst P) (inst Q) := by
  obtain ⟨_,test⟩ := List.mem_filter.mp mem
  rw [Bool.and_eq_true,covers_iff A,accepts_iff U rows D C A all] at test
  exact test.symm

theorem pool_complete (A : Alphabet rank) (all : ∀ i, i ∈ rows)
    (R : Public rank n) (h : Admissible U D C R) (above : Above R (inst Q)) :
    ∃ P ∈ pool U rows D C base Q, inst P = R := by
  obtain ⟨_,p,rfl⟩ := h.pattern A
  obtain ⟨P,m,same⟩ := prune_complete A p Q above
  refine ⟨P,List.mem_filter.mpr ⟨m,?_⟩,same⟩
  rw [Bool.and_eq_true,covers_iff A,accepts_iff U rows D C A all,same]
  exact ⟨above,h⟩

theorem patterns_basis (A : Alphabet rank) (all : ∀ i, i ∈ rows) :
    Basis U D C (inst Q) inst (patterns U rows D C base Q) := by
  have front := frontier_spec _ (covers_iff (X := Nat) (Y := Nat) A base)
    (pool U rows D C base Q)
  refine ⟨fun p m => pool_sound U rows D C base Q A all p (front.from_pool p m),?_,
    front.antichain⟩
  intro R ok above
  obtain ⟨p,m,rfl⟩ := pool_complete U rows D C base Q A all R ok above
  exact front.dominates p m

end JCA.Maximal
