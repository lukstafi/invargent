import InvarGenT.Rational.Axis

namespace InvarGenT.Rational
variable {A B : Axis} {I : Type}

private theorem extremal (P : I → Prop) (R : I → I → Prop)
    (trans : ∀ {x y z}, R x y → R y z → R x z)
    (total : ∀ x y, R x y ∨ R y x) {is : List I} (existsP : ∃ i ∈ is, P i) :
    ∃ i ∈ is, P i ∧ ∀ j ∈ is, P j → R j i := by
  induction is with
  | nil => simp at existsP
  | cons i is ih =>
    by_cases tail : ∃ j ∈ is, P j
    · obtain ⟨m,mem,hm,greatest⟩ := ih tail
      by_cases wins : P i ∧ R m i
      · refine ⟨i,.head _,wins.1,?_⟩
        intro j mj hj
        rcases List.mem_cons.mp mj with rfl | later
        · exact (total _ _).elim id id
        · exact trans (greatest _ later hj) wins.2
      · refine ⟨m,.tail _ mem,hm,?_⟩
        intro j mj hj
        rcases List.mem_cons.mp mj with rfl | later
        · exact (total _ _).resolve_right (fun h => wins ⟨hj,h⟩)
        · exact greatest _ later hj
    · obtain ⟨j,mj,hj⟩ := existsP
      rcases List.mem_cons.mp mj with rfl | later
      · refine ⟨_,.head _,hj,?_⟩
        intro k mk hk
        rcases List.mem_cons.mp mk with rfl | later
        · exact (total _ _).elim id id
        · exact (tail ⟨k,later,hk⟩).elim
      · exact (tail ⟨_,later,hj⟩).elim

private theorem strictly_between (is : List I) (g : I → B.V)
    (lo hi : I → Prop) (sep : ∀ i ∈ is, lo i → ∀ j ∈ is, hi j → ¬ B.le (g j) (g i)) :
    ∃ y, (∀ i ∈ is, lo i → ¬ B.le y (g i)) ∧ (∀ j ∈ is, hi j → ¬ B.le (g j) y) := by
  have lower := @extremal I lo (fun x y => B.le (g x) (g y))
    (fun h h' => B.trans h h') (fun _ _ => B.total _ _) is
  have upper := @extremal I hi (fun x y => B.le (g y) (g x))
    (fun h h' => B.trans h' h) (fun _ _ => B.total _ _) is
  by_cases someLo : ∃ i ∈ is, lo i
  · obtain ⟨l,ml,hl,largest⟩ := lower someLo
    by_cases someHi : ∃ j ∈ is, hi j
    · obtain ⟨u,mu,hu,smallest⟩ := upper someHi
      obtain ⟨y,left,right⟩ := B.dense (sep l ml hl u mu hu)
      exact ⟨y,fun i m h => B.strict_left (largest i m h) left,
        fun j m h => B.strict_right right (smallest j m h)⟩
    · obtain ⟨y,left⟩ := B.above (g l)
      exact ⟨y,fun i m h => B.strict_left (largest i m h) left,
        fun j m h => (someHi ⟨j,m,h⟩).elim⟩
  · by_cases someHi : ∃ j ∈ is, hi j
    · obtain ⟨u,_,_,smallest⟩ := upper someHi
      obtain ⟨y,right⟩ := B.below (g u)
      exact ⟨y,fun i m h => (someLo ⟨i,m,h⟩).elim,
        fun j m h => B.strict_right right (smallest j m h)⟩
    · exact ⟨B.cast 0,fun i m h => (someLo ⟨i,m,h⟩).elim,
        fun j m h => (someHi ⟨j,m,h⟩).elim⟩

/-- Match the position of x among finitely many endpoints. Repeated
    endpoints and equality with x are allowed. -/
theorem match_cut (is : List I) (f : I → A.V) (g : I → B.V)
    (same : ∀ i ∈ is, ∀ j ∈ is, A.le (f i) (f j) ↔ B.le (g i) (g j)) (x : A.V) :
    ∃ y, ∀ i ∈ is, (A.le x (f i) ↔ B.le y (g i)) ∧ (A.le (f i) x ↔ B.le (g i) y) := by
  by_cases hit : ∃ i ∈ is, x = f i
  · obtain ⟨i,m,rfl⟩ := hit
    exact ⟨g i,fun j n => ⟨same _ m _ n,same _ n _ m⟩⟩
  · obtain ⟨y,left,right⟩ := strictly_between (B := B) is g (fun i => ¬ A.le x (f i))
      (fun j => ¬ A.le (f j) x) (fun i mi h j mj k e =>
        k (A.trans ((same j mj i mi).mpr e) (A.strict_of_not h)))
    refine ⟨y,?_⟩
    intro i m
    have distinct (p : A.le x (f i)) (q : A.le (f i) x) : False :=
      hit ⟨i,m,A.antisymm p q⟩
    exact ⟨⟨fun h => B.strict_of_not (right _ m (distinct h)),
      fun h => Classical.byContradiction fun n => left _ m n h⟩,
      ⟨fun h => B.strict_of_not (left _ m (fun p => distinct p h)),
      fun h => Classical.byContradiction fun n => right _ m n h⟩⟩

end InvarGenT.Rational
