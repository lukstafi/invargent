import JCA.LinearExamples.Track

namespace JCA.LinearExamples
open Pattern Certificate
variable {S H B : Type} {rank : S → Nat} {n m : Nat}

abbrev Tuple (rank : S → Nat) (n m : Nat) := Fin n → Term rank m

/-- Number just the holes in the protected list. Map other parameters to
    the values they took in one activating valuation. -/
theorem number (L : List (Pattern rank H)) (len : L.length ≤ m)
    (base : Tree rank) (ρ₀ : H → Tree rank) :
    ∃ (a : H → Term rank m) (fill : (H → Tree rank) → Inputs rank m),
      (∀ x, hole x ∈ L → ∃ j, a x = hole j ∧ ∀ y, occurs j (a y) → x = y) ∧
      (∀ ρ x, hole x ∈ L → (a x).eval (fill ρ) = ρ x) ∧
      ∀ x, (a x).eval (fill ρ₀) = ρ₀ x := by
  classical
  let ix (x : H) (h : hole x ∈ L) :=
    Fin.castLE len (List.mem_iff_get.mp h).choose
  let a (x : H) : Term rank m := if h : hole x ∈ L then hole (ix x h) else lift (ρ₀ x)
  let fill (ρ : H → Tree rank) (i : Fin m) := match L[i.val]? with
    | some (hole x) => ρ x
    | _ => base
  have get (x : H) (h : hole x ∈ L) : L[(ix x h).val]? = some (hole x) := by
    rw [List.getElem?_eq_getElem (show (ix x h).val < L.length from (List.mem_iff_get.mp h).choose.isLt)]
    exact congrArg some (List.mem_iff_get.mp h).choose_spec
  have atIx (ρ : H → Tree rank) (x : H) (h : hole x ∈ L) :
      (a x).eval (fill ρ) = ρ x := by
    simp only [a,dif_pos h,eval,fill,get x h]
  refine ⟨a,fill,?_,atIx,?_⟩
  · intro x h
    refine ⟨ix x h,dif_pos h,fun y occ => ?_⟩
    by_cases hy : hole y ∈ L
    · simp only [a,dif_pos hy,occurs] at occ
      have eq := get x h
      rw [occ,get y hy] at eq
      exact (hole.inj (Option.some.inj eq)).symm
    · simp [a,hy] at occ
  · intro x
    by_cases hx : hole x ∈ L
    · exact atIx ρ₀ x hx
    · simp [a,hx]

def width (n : Nat) (es : Samples rank (Fin n) B) := n + volume (names n) es

theorem finite_names (A : Alphabet rank) (U : Fin n → Prop) (D C : Constraint rank (Fin n))
    {es : Samples rank (Fin n) B} (nd : Independent (names n) es)
    (ans : Prefix U D C es) :
    ∃ P : Tuple rank n (width n es), Fresh U P ∧ Ordinary D C (inst P) ∧ Covers es (inst P) := by
  obtain ⟨H,P,fresh,ok,cov⟩ := (prefix_iff A U D C es).mp ans
  obtain ⟨M,ml,tr⟩ := track A.base (coords n) nd cov
  obtain ⟨v,⟨ρ₀,hv⟩,d⟩ := (ok ()).1
  let L := List.ofFn P ++ M
  have le : L.length ≤ width n es := by
    simp only [L,List.length_append,List.length_ofFn]
    exact Nat.add_le_add_left ml n
  obtain ⟨a,fill,idx,kept,act⟩ := number L le A.base ρ₀
  refine ⟨fun i => (P i).sub a,?_,?_,?_⟩
  · intro i hi
    obtain ⟨x,eq,prev⟩ := fresh i hi
    obtain ⟨j,aj,only⟩ := idx x (List.mem_append_left _ (List.mem_ofFn.mpr ⟨i,eq⟩))
    refine ⟨j,by simp only [eq,sub,aj],fun k lt occ => ?_⟩
    obtain ⟨y,hy,e⟩ := (occurs_sub _ _ _).mp occ
    exact prev k lt (only y e ▸ hy)
  · intro u
    refine ⟨⟨v,⟨fill ρ₀,fun i => ?_⟩,d⟩,?_⟩
    · rw [eval_sub,funext act]
      exact hv _
    · rintro w ⟨σ,eq⟩
      exact (ok u).2 w ⟨fun x => (a x).eval σ,fun i => (eq i).trans (eval_sub _ _ _)⟩
  · apply tr (sub a)
    intro ρ
    exact ⟨fill ρ,fun x hx => kept ρ x (List.mem_append_right _ hx),fun _ => rfl⟩

end JCA.LinearExamples
