import JCA.Constants.MaximalColours

namespace JCA.Constants.Pair
open Colouring

variable {S : Type} {rank : S → Nat} {n m k : Nat}
    {K : Pair rank} {G : Graph n m} {U : Names k n → Prop}
    {R : Relation rank (Names k n)}

/-- With universal palette inputs every answer is maximal. Arbitrary
    input colours force all tuples of the corresponding template to occur. -/
theorem universal_maximal (inputs : ∀ i, U (palette n i))
    (ok : Solution U (K.D G k) (K.C k n) R) : Maximal U (K.D G k) (K.C k n) R := by
  obtain ⟨out,c,hc,sub⟩ := extend ok
  apply maximal_iff.mpr
  refine ⟨out,c,hc,sub.eq ?_⟩
  obtain ⟨⟨_,E,valid,rfl⟩,_⟩ := ok
  obtain ⟨play,legal,win⟩ := valid (fun _ => K.light)
  intro g h
  have mem : projects E (play g) := ⟨_,win g⟩
  have same : play g = g := by
    funext i
    cases i using Fin.addCases with
    | left i => exact legal.1 _ _ (inputs i)
    | right v =>
      exact ((copies c _).mp (sub _ mem) v).trans
        ((legal.1 _ _ (inputs (c v))).trans ((copies c _).mp h v).symm)
  rwa [same] at mem

theorem universal_iff :
    Solution (fun i => i.val < k) (K.D G k) (K.C k n) R ↔
      ∃ c : Fin n → Fin k, Proper G c ∧ R = inst (template rank c) := by
  constructor
  · intro ok
    exact (maximal_iff.mp (universal_maximal (fun i => i.isLt) ok)).2
  · intro exists_c
    exact (maximal_iff.mpr ⟨by intro v; simp [vertex],exists_c⟩).1

private def swap (a b i : Fin k) := if i = a then b else if i = b then a else i

private theorem twice (a b i : Fin k) : swap a b (swap a b i) = i := by
  by_cases x : i = a
  · subst i; simp [swap]
  by_cases y : i = b
  · subst i; simp [swap,x]
  · simp [swap,x,y]

/-- With at least two colours a nonempty graph cannot have a greatest
    answer, even when every vertex is isolated. -/
theorem no_principal (nonempty : 0 < n) (two : 2 ≤ k) :
    ¬ Principal U (K.D G k) (K.C k n) R := by
  intro p
  obtain ⟨_,c,proper,_,unique⟩ := principal_iff.mp p
  let v : Fin n := ⟨0,nonempty⟩
  let a := c v
  obtain ⟨b,ne⟩ : ∃ b : Fin k, b ≠ a := by
    by_cases h : a.val = 0
    · exact ⟨⟨1,by omega⟩,fun e => by have ne : 1 = a.val := congrArg Fin.val e; omega⟩
    · exact ⟨⟨0,by omega⟩,fun e => h (congrArg Fin.val e).symm⟩
  have good : Proper G (swap a b ∘ c) := by
    intro e eq
    apply proper e
    simpa [Function.comp_def,twice] using congrArg (swap a b) eq
  exact ne (by simpa [Function.comp_def,swap,a] using congrFun (unique _ good) v)

end JCA.Constants.Pair
