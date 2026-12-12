import JCA.Designated.Expand

namespace JCA.Designated.Frontier
open Pattern Certificate Decision Classical

variable {S : Type} {rank : S → Nat} {n : Nat}

/-- The second tuple is obtained from the first by a substitution σ.
    A written first-stage constructor is fixed at both stages. -/
structure Phase (rank : S → Nat) (n : Nat) where
  z : Zero rank
  σ : Bodies rank n
  marks : List (Term rank n)
  fixed : List (Term rank n)
  later : List (Term rank n)
  holes : ∀ i, hole i ∈ marks
  children : ∀ {g : S} {args : Fin (rank g) → Term rank n},
    node g args ∈ fixed → ∀ i, args i ∈ marks
  keep : ∀ t ∈ fixed, t.sub σ ∈ later

namespace Phase
variable (P : Phase rank n)

noncomputable def second (p : Term rank n) := Generators.shrink P.z P.later (p.sub P.σ)

def ref (t v : Term rank n) := ∃ p, Below P.marks t p ∧ P.second p = v

theorem make {g : S} (args : Fin (rank g) → Term rank n) :
    Made (P.ref (node g args)) (P.second (node g args)) := by
  have h := ((Below.make P.holes args).substitute P.σ).shrink P.z P.later
  apply h.compose
  rintro v ⟨_,⟨u,s,rfl⟩,rfl⟩
  exact .leaf ⟨u,s,rfl⟩

noncomputable def first (p : Term rank n) : Term rank n :=
  match p with
  | .hole x => hole x
  | .node g args =>
    if node g args ∈ P.fixed then node g (fun i => first (args i))
    else expand P.z (P.ref (node g args)) (fun _ h => first h.choose)
      (P.second (node g args))
termination_by height p
decreasing_by
  · exact shorter args _
  · exact h.choose_spec.1.bound.1

noncomputable def read (t v) (h : P.ref t v) := P.first h.choose

@[simp] theorem first_hole (x) : P.first (hole x) = hole x := by rw [first]

theorem first_keep {g : S} {args : Fin (rank g) → Term rank n} (m : node g args ∈ P.fixed) :
    P.first (node g args) = node g (fun i => P.first (args i)) := by rw [first,if_pos m]

theorem first_expand {g : S} {args : Fin (rank g) → Term rank n} (m : node g args ∉ P.fixed) :
    P.first (node g args) = expand P.z (P.ref (node g args)) (P.read (node g args))
      (P.second (node g args)) := by rw [first,if_neg m]; rfl

noncomputable def ν := Generators.inputs P.z P.later P.σ

/-- Every first-stage value still maps to its compressed second-stage
    image, including values not explicitly marked. -/
theorem commute (p : Term rank n) : (P.first p).sub P.ν = P.second p := by
  cases p with
  | hole x => rw [first_hole]; rfl
  | node g args =>
    by_cases yes : node g args ∈ P.fixed
    · have m := P.keep _ yes
      rw [sub] at m
      rw [P.first_keep yes,sub,second,sub,Generators.shrink_mark _ _ m]
      apply congrArg (node g)
      funext i
      exact commute (args i)
    · rw [P.first_expand yes]
      apply expand_eval _ _ _ _ _ (P.make args)
      intro v h
      exact (commute h.choose).trans h.choose_spec.2
termination_by height p
decreasing_by
  · exact shorter args _
  · exact h.choose_spec.1.bound.1

theorem first_scope (p : Term rank n) (x) (occ : occurs x (P.first p)) : occurs x p := by
  cases p with
  | hole => rwa [first_hole] at occ
  | node g args =>
    by_cases yes : node g args ∈ P.fixed
    · rw [P.first_keep yes] at occ
      obtain ⟨i,o⟩ := occ
      exact ⟨i,first_scope (args i) _ o⟩
    · rw [P.first_expand yes] at occ
      obtain ⟨_,⟨v,h,rfl⟩,o⟩ := (expand_made ..).occ occ
      exact h.choose_spec.1.scope (first_scope h.choose _ o)
termination_by height p
decreasing_by
  all_goals subst_vars
  · exact shorter args _
  · exact h.choose_spec.1.bound.1

end Phase
end JCA.Designated.Frontier
