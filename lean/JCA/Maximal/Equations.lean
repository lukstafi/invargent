import JCA.Maximal.Patterns

namespace JCA.Maximal
open Pattern Certificate
variable {S I X Y : Type} {rank : S → Nat} {n : Nat}

abbrev Presentation (rank : S → Nat) (n : Nat) := Constraint rank (Fin n ⊕ Nat)

/-- Check validity on the actual presentation returned to the caller.
    Only the order and the branch tests forget the auxiliary names. -/
structure Solutions (U : Fin n → Prop) (D C : I → Constraint rank (Fin n))
    (seed : Public rank n) (result : List (Presentation rank n)) : Prop
    extends Basis U D C seed projects result where
  valid : ∀ E ∈ result, Valid U E

variable (U : Fin n → Prop) [DecidablePred U] [DecidableEq S] (rows : List I)
    (D C : I → Constraint rank (Fin n)) (base : Tree rank)

def extend [DecidableEq Y] (Q : Tuple rank n Y) : List (Presentation rank n) :=
  (patterns U rows D C base Q).map (fun P => Decision.Finite.emit U P)

theorem extensions (A : Alphabet rank) (all : ∀ i, i ∈ rows)
    [DecidableEq Y] (Q : Tuple rank n Y) :
    Solutions U D C (inst Q) (extend U rows D C base Q) := by
  have basis := patterns_basis U rows D C base Q A all
  have fresh (P : Candidate rank n) (m : P ∈ patterns U rows D C base Q) :=
    ((admissible_iff A P).mp (basis.sound P m).1).1
  constructor
  · apply basis.map
    intro P m
    rw [Decision.Finite.emit_eq U P (fresh P m)]
    exact (presentation_exact U P).eq
  · intro E mem
    obtain ⟨P,m,rfl⟩ := List.mem_map.mp mem
    rw [Decision.Finite.emit_eq U P (fresh P m)]
    exact presentation_valid U P (fresh P m)

variable [DecidableEq X] (seed : Constraint rank (Fin n ⊕ X))

/-- An inconsistent seed has no public instance to bound the search.
    The empty list is a different result. It means a consistent seed
    has no admissible extension. -/
def maximize : Option (List (Presentation rank n)) :=
  (Decision.unify seed).map (fun μ => extend U rows D C base (public μ))

theorem consistent_iff :
    (maximize U rows D C base seed).isSome = true ↔ ∃ g, projects seed g := by
  rw [maximize,Option.isSome_map',Decision.unify_iff base]
  constructor
  · rintro ⟨θ,h⟩
    refine ⟨fun i => θ (.inl i),fun x => θ (.inr x),?_⟩
    have eq : Sum.elim (fun i => θ (.inl i)) (fun x => θ (.inr x)) = θ := by
      funext s
      cases s <;> rfl
    rwa [eq]
  · rintro ⟨g,b,h⟩; exact ⟨_,h⟩

theorem maximize_spec (A : Alphabet rank) (all : ∀ i, i ∈ rows)
    {result} (run : maximize U rows D C base seed = some result) :
    Solutions U D C (projects seed) result := by
  obtain ⟨μ,eq,rfl⟩ := Option.map_eq_some'.mp run
  rw [projects_mgu (Decision.unify_mgu eq)]
  exact extensions U rows D C base A all _

/-- A successful seed always returns at least one answer. Every result
    is maximal against all valid presentations. -/
theorem successful (A : Alphabet rank) (all : ∀ i, i ∈ rows)
    (valid : Valid U seed) (accepted : Answers D C (projects seed)) :
    ∃ result, maximize U rows D C base seed = some result ∧ result ≠ [] ∧
      Solutions U D C (projects seed) result := by
  obtain ⟨play,_,win⟩ := valid (fun _ => base)
  have sat : projects seed (play (fun _ => base)) := ⟨_,win _⟩
  obtain ⟨result,ok⟩ := Option.isSome_iff_exists.mp
    ((consistent_iff U rows D C base seed).mpr ⟨_,sat⟩)
  have proof := maximize_spec U rows D C base seed A all ok
  exact ⟨result,ok,proof.nonempty ⟨⟨X,seed,rfl,valid⟩,accepted⟩,proof⟩

/-- Exact membership by public projection for an arbitrary competitor.
    Its auxiliary names need neither an enumeration nor a decision
    procedure for equality. -/
theorem all_maxima (A : Alphabet rank) (all : ∀ i, i ∈ rows)
    {result} (run : maximize U rows D C base seed = some result)
    (F : Constraint rank (Fin n ⊕ Y)) :
    (∃ E ∈ result, projects E = projects F) ↔
      IsMax U D C (projects F) ∧ Above (projects F) (projects seed) :=
  (maximize_spec U rows D C base seed A all run).exact_list _

theorem witnesses_for_output (A : Alphabet rank) (all : ∀ i, i ∈ rows)
    {result} (run : maximize U rows D C base seed = some result)
    (E) (mem : E ∈ result) :
    ∃ w, witnesses base E seed = some w ∧ Witnesses E seed w := by
  have above := ((maximize_spec U rows D C base seed A all run).sound E mem).2
  obtain ⟨w,h⟩ := Option.isSome_iff_exists.mp ((witnesses_correct A base E seed).mpr above)
  exact ⟨_,h,witnesses_sound A base h⟩

end JCA.Maximal
