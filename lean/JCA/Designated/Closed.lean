import JCA.Designated.Ordinary

namespace JCA.Designated
open Pattern

variable {S X B : Type} {rank : S → Nat} {n : Nat}

def keep (source : X → Prop) [DecidablePred source] (a : Tree rank) (x : X) :=
  if source x then hole x else lift a

theorem occurs_keep {source : X → Prop} [DecidablePred source] {a : Tree rank}
    {p : Pattern rank X} {x} (h : occurs x (p.sub (keep source a))) :
    occurs x p ∧ source x := by
  obtain ⟨y,m,o⟩ := (occurs_sub ..).mp h
  unfold keep at o
  split at o
  · rename_i s
    cases (show x = y from o)
    exact ⟨m,s⟩
  · exact (no_lift _ _ o).elim

theorem unifies_sub {E : Constraint rank X} {V : X → Pattern rank X} (h : Unifies E V)
    (σ : X → Pattern rank X) : Unifies E (fun x => (V x).sub σ) := by
  intro e m
  rw [← sub_sub,← sub_sub,h e m]

variable {U T : Mask n} [DecidablePred T] {R : Read n B} {E : Matrix rank n B}

theorem direct_necessary (A : Alphabet rank) (closed : Closed U T R)
    (yes : Leading U T R E) : (direct U T R).Wins E := by
  classical
  obtain ⟨w,G,allowed,scope,ok⟩ := (leading_generic U T R E A).mp yes
  let drop := keep (input (B := B) U T) A.base
  refine Information.realize ?_ (unifies_sub ok drop)
  constructor
  · intro x s
    have eq : values T w G x = hole x := by
      unfold values
      cases x with
      | inr b => exact scope.1 _ trivial
      | inl i => rw [replace,if_neg s.2,sub,scope.1 (.inl i) s.1]
    simp only [eq,sub,drop,keep,if_pos (show input U T x from s)]
  · rintro (i|b) moved y occ
    · obtain ⟨orig,src⟩ := occurs_keep occ
      refine ⟨src,?_⟩
      rw [values,replace] at orig
      change if T i then R i y else (leading U).sees (.inl i) y
      split
      · rename_i hi
        rw [if_pos hi] at orig
        obtain ⟨z,h,o⟩ := (occurs_sub ..).mp orig
        have read := allowed i hi z h
        by_cases s : (leading U).source z
        · rw [scope.1 z s] at o
          cases (show y = z from o)
          exact read
        · cases z with
          | inr => exact (s trivial).elim
          | inl e => exact closed _ hi e s read _ src (scope.2 _ s y o).2
      · rename_i kept
        rw [if_neg kept,sub] at orig
        exact (scope.2 (.inl i) (fun u => moved ⟨u,kept⟩) y orig).2
    · exact (moved trivial).elim

theorem closed_iff (A : Alphabet rank) (closed : Closed U T R) :
    Leading U T R E ↔ (direct U T R).Wins E := by
  constructor
  · exact direct_necessary A closed
  · intro h
    obtain ⟨V,scope,wins⟩ := (Information.generic A).mp h
    exact direct_sufficient A scope wins

theorem closed_criterion (A : Alphabet rank) (closed : Closed U T R)
    {P} (mgu : MGU E P) :
    Leading U T R E ↔ (direct U T R).Scope P :=
  (closed_iff A closed).trans (Information.criterion A mgu)

theorem leading_trailing (A : Alphabet rank) (yes : Leading U T R E) : Trailing U T E := by
  classical
  have any := monotone U T R E (R' := fun _ _ => True) (fun _ _ _ _ => trivial) yes
  have closed : Closed U T (B := B) (fun _ _ => True) := fun _ _ _ _ _ _ _ _ => trivial
  obtain ⟨V,scope,ok⟩ := (Information.generic A).mp (direct_necessary A closed any)
  let drop := keep (trailing (B := B) U T).source A.base
  refine Information.realize ?_ (unifies_sub ok drop)
  constructor
  · rintro (i|b) src
    · change retained U T i at src
      simp only [scope.1 (.inl i) src,sub,drop,keep,if_pos
        (show (trailing (B := B) U T).source (.inl i) from src)]
    · exact False.elim src
  · intro x hx y occ
    obtain ⟨orig,s⟩ := occurs_keep occ
    refine ⟨s,?_⟩
    cases y with
    | inr => exact False.elim s
    | inl j =>
      cases x with
      | inr => trivial
      | inl i =>
        have seen := (scope.2 (.inl i) hx _ orig).2
        by_cases moved : T i
        · exact Or.inl moved
        · change (if T i then True else _) at seen
          rw [if_neg moved] at seen
          exact Or.inr seen

end JCA.Designated
