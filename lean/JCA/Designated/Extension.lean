import JCA.Designated.Required

namespace JCA.Designated.Seed
open Pattern

variable {S I B : Type} {rank : S → Nat} {n : Nat}
    (U K : Mask n) (order : Comparison n) (T : Mask n) [DecidablePred T] (mode : Rule)
    (D C : I → System rank n) (pub : Comparison n) (priv : Mask n)
    [DecidableEq S] [DecidableEq B] [DecidablePred U] [DecidablePred K] [DecidableRel order]
    [DecidableRel pub] [DecidablePred priv] (rows : List I) (a : Tree rank)
    (packing : Certificate.Packing rank) (E : Matrix rank n B)

/-- An inconsistent seed returns none. The output records an explicit
    bound on the private name space of the returned presentations. -/
def extend : Option (Σ m, List (Matrix rank n (Fin m))) :=
  (Decision.unify E).map fun μ =>
    ⟨_,maximize U K order T mode D C pub priv rows a (Maximal.public μ) packing⟩

theorem consistent :
    (extend U K order T mode D C pub priv rows a packing E).isSome ↔ ∃ g, projects E g := by
  rw [extend,Option.isSome_map',Decision.unify_iff a]
  constructor
  · rintro ⟨θ,h⟩
    refine ⟨fun i => θ (.inl i),fun x => θ (.inr x),?_⟩
    have eq : Sum.elim (fun i => θ (.inl i)) (fun x => θ (.inr x)) = θ := by
      funext y; cases y <;> rfl
    rwa [eq]
  · exact fun ⟨_,_,h⟩ => ⟨_,h⟩

theorem extension (A : Alphabet rank) (all : ∀ i, i ∈ rows) {out}
    (hit : extend U K order T mode D C pub priv rows a packing E = some out) :
    Basis U K order T mode D C pub priv (projects E) out.2 := by
  obtain ⟨μ,h,rfl⟩ := Option.map_eq_some'.mp hit
  rw [Maximal.projects_mgu (Decision.unify_mgu h)]
  exact maxima _ _ _ _ _ _ _ _ _ _ _ _ _ A all

theorem successful (A : Alphabet rank) (all : ∀ i, i ∈ rows)
    (ok : LeadAnswer U K order T mode D C (reads pub priv) E) :
    ∃ out, extend U K order T mode D C pub priv rows a packing E = some out ∧ out.2 ≠ [] ∧
      Basis U K order T mode D C pub priv (projects E) out.2 := by
  obtain ⟨g,h⟩ := free_inputs U T _ E a ok.2.1 (fun _ => a)
  obtain ⟨out,e⟩ := Option.isSome_iff_exists.mp
    ((consistent U K order T mode D C pub priv rows a packing E).mpr ⟨g,_,h⟩)
  have b := extension _ _ _ _ _ _ _ _ _ _ _ _ _ A all e
  exact ⟨_,e,b.inhabited.mpr ⟨_,⟨_,_,rfl,ok⟩,.refl _⟩,b⟩

theorem maximal_iff (A : Alphabet rank) (all : ∀ i, i ∈ rows) {out}
    (hit : extend U K order T mode D C pub priv rows a packing E = some out) :
    IsMax U K order T mode D C pub priv (projects E) ↔
      ∃ F ∈ out.2, projects F = projects E := by
  rw [(extension _ _ _ _ _ _ _ _ _ _ _ _ _ A all hit).exact_list]
  exact ⟨fun h => ⟨h,.refl _⟩,And.left⟩

end JCA.Designated.Seed
