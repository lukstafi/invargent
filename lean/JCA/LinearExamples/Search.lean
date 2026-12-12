import JCA.LinearExamples.Height

namespace JCA.LinearExamples
open Pattern Certificate
variable {S B : Type} {rank : S → Nat} {n m r : Nat}
    {D C : Constraint rank (Fin n)} {U : Fin n → Prop}
    {es : Samples rank (Fin n) B} {P : Tuple rank n m} {η : Inputs rank m}

variable (letters : List S) (test : Tuple rank n m → Bool)

/-- The fuel counts increments, so a limit of zero still checks
    the initial level. Start at zero to include empty tuples. -/
def search : Nat → Nat → Option (Nat × Tuple rank n m)
  | d, 0 => ((pool rank letters n m d).find? test).map (d,·)
  | d, k+1 =>
    match (pool rank letters n m d).find? test with
    | some Q => some (d,Q)
    | none => search (d+1) k

variable {letters test} {d k a : Nat}

theorem search_sound (all : ∀ s, s ∈ letters) (hit : search letters test d k = some (a,P)) :
    test P = true ∧ Fits P a ∧ d ≤ a ∧ a ≤ d + k := by
  induction k generalizing d with
  | zero =>
    rw [search] at hit
    obtain ⟨T,ok,eq⟩ := Option.map_eq_some'.mp hit
    cases eq
    exact ⟨List.find?_some ok,(pool_iff all _).mp (List.mem_of_find?_eq_some ok),
      Nat.le_refl _,Nat.le_refl _⟩
  | succ k ih =>
    rw [search] at hit
    split at hit
    · rename_i T yes
      cases hit
      exact ⟨List.find?_some yes,(pool_iff all _).mp (List.mem_of_find?_eq_some yes),
        Nat.le_refl _,Nat.le_add_right ..⟩
    · obtain ⟨ok,fit,l,u⟩ := ih hit
      exact ⟨ok,fit,by omega,by omega⟩

theorem search_complete (all : ∀ s, s ∈ letters) (ok : test P = true) (fit : Fits P (d+k)) :
    ∃ a Q, search letters test d k = some (a,Q) ∧
      ∀ b T, d ≤ b → test T = true → Fits T b → a ≤ b := by
  induction k generalizing d with
  | zero =>
    rw [search]
    cases h : (pool rank letters n m d).find? test with
    | none => exact (List.find?_eq_none.mp h P ((pool_iff all d).mpr fit) ok).elim
    | some T => exact ⟨_,_,rfl,fun _ _ le _ _ => le⟩
  | succ k ih =>
    rw [search]
    split
    · exact ⟨_,_,rfl,fun _ _ le _ _ => le⟩
    · rename_i no
      obtain ⟨a,Q,yes,least⟩ := ih (d := d+1) (by rw [show d+1+k = d+(k+1) by omega]; exact fit)
      refine ⟨a,Q,yes,fun b T le good fits => least b T ?_ good fits⟩
      apply Nat.lt_of_le_of_ne le
      rintro rfl
      exact List.find?_eq_none.mp no T ((pool_iff all _).mpr fits) good

end JCA.LinearExamples
