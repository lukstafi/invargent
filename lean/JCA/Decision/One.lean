import JCA.Decision.Solve
import JCA.Decision.Search
import JCA.Decision.Graph

namespace JCA.Decision
open Certificate

variable {S : Type} {rank : S → Nat} {n : Nat} [DecidableEq S]
  (U : Fin n → Prop) [DecidablePred U] (letters : List S)
  (D C : Constraint rank (Fin n))

def verify (B : Bodies rank n) : Bool :=
  check (D.map (Eqn.map B)) (C.map (Eqn.map B))

theorem verify_iff (A : Alphabet rank) (B : Bodies rank n) :
    verify D C B = true ↔ Checks D C B :=
  (check_correct A _ _).trans (check_iff A)

omit [DecidablePred U] in
theorem possible (A : Alphabet rank)
    (answer : HasPrefixAnswer U (fun _ : Unit => D) (fun _ => C)) :
    (unify (D ++ C)).isSome = true := by
  obtain ⟨_,_,_,rows⟩ := answer
  obtain ⟨g,instanceOf,hit⟩ := (rows ()).1
  have post := (rows ()).2 g instanceOf hit
  exact (unify_iff A.base _).mpr ⟨g,fun e m => (List.mem_append.mp m).elim (hit e) (post e)⟩

/-- Depth-bounded synthesis for a single implication. The bound is
    calculated from the actual constraints and the prefix length. -/
def one : Option (Nat × Bodies rank n) :=
  if (unify (D ++ C)).isSome then
    best U letters (verify D C) (depthBound n (written D C).nodes.length)
  else none

def decideOne : Bool := (one U letters D C).isSome

theorem one_iff (all : ∀ s, s ∈ letters) (A : Alphabet rank) :
    decideOne U letters D C = true ↔
      HasPrefixAnswer U (fun _ : Unit => D) (fun _ => C) := by
  rw [decideOne,one]
  by_cases hit : (unify (D ++ C)).isSome
  case neg =>
    rw [if_neg hit]
    exact ⟨fun h => by contradiction,fun h => (hit (possible U D C A h)).elim⟩
  rw [if_pos hit,search_iff all]
  constructor
  · rintro ⟨B,s,yes,_⟩
    exact (term_strategy _ A _ _).mpr ⟨B,s,(verify_iff _ _ A _).mp yes⟩
  · intro h
    obtain ⟨B,η,ok⟩ := (good_iff A U D C).mp h
    obtain ⟨T,θ,good,_,_,depth,_⟩ := shorten A (written D C) ok
    exact ⟨T,good.scope,(check_correct A _ _).mpr ⟨⟨θ,good.active⟩,good.relevance⟩,
      fun j _ => (height_iff _).mp (within_eval (depth j))⟩

theorem one_height (all : ∀ s, s ∈ letters) (A : Alphabet rank)
    {d : Nat} {B : Bodies rank n} (yes : one U letters D C = some (d,B)) :
    Strategy U B ∧ Checks D C B ∧ Fits U B d ∧
      ∀ T, Strategy U T → Checks D C T → ∀ k, Fits U T k → d ≤ k := by
  unfold one at yes
  split at yes <;> try contradiction
  have w := (optimal all yes).2
  exact ⟨w.scope,(verify_iff _ _ A _).mp w.yes,w.fits,fun T scope checks =>
    w.least T scope ((verify_iff _ _ A _).mpr checks)⟩

def decidableOne (all : ∀ s, s ∈ letters) (A : Alphabet rank) :
    Decidable (HasPrefixAnswer U (fun _ : Unit => D) (fun _ => C)) :=
  decidable_of_iff _ (one_iff U letters D C all A)

end JCA.Decision
