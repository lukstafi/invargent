import JCA.RationalTransfer.Binary

namespace JCA.RationalTransfer
open RationalReplay RationalTrees Binary

variable {Q X : Type} (l r : Q → T X)

theorem generate (p : Bin Q) (one : One p) :
    GeneratedF l r (run l p) (run r p) := by
  induction p with
  | a =>
    rw [run,run,atom]
    exact .node _ _ _ (fun i => nomatch i)
  | b => exact one.elim
  | hole q => exact .slot q
  | fork u v ih jh =>
    rw [run,run,fork,fork]
    apply GeneratedF.node
    intro i
    split
    · exact ih one.1
    · exact jh one.2

private theorem components {a b : T X} (f : Fin (arity (Letter.fork (X := X))) → T X)
    (h : f ⟨0,Nat.zero_lt_succ _⟩ = a) (k : f ⟨1,Nat.lt_succ_self _⟩ = b) :
    Rational.Tree.node .fork f = fork a b := by
  unfold fork
  apply congrArg
  funext i
  rcases Signature.two i with rfl | rfl
  · exact h
  · exact k

/-- A finite joint derivation over the extended signature can use
    only old constructors wherever its first observation is old.
    The slot leaves themselves need no finiteness assumption. -/
theorem reify {x y : T X} (h : GeneratedF l r x y) (old : Old x) :
    ∃ p : Bin Q, One p ∧ x = run l p ∧ y = run r p := by
  induction h with
  | slot q => exact ⟨.hole q,trivial,rfl,rfl⟩
  | node f xs ys _ ih =>
    obtain ⟨b,eq⟩ := old.root
    subst f
    cases b
    · refine ⟨.a,trivial,?_,?_⟩
      · rw [run,atom]; apply congrArg; funext i; exact nomatch i
      · rw [run,atom]; apply congrArg; funext i; exact nomatch i
    · obtain ⟨u,one,hu,ku⟩ := ih ⟨0,Nat.zero_lt_succ _⟩ (old.child _)
      obtain ⟨v,two,hv,kv⟩ := ih ⟨1,Nat.lt_succ_self _⟩ (old.child _)
      exact ⟨.fork u v,⟨one,two⟩,components xs hu hv,components ys ku kv⟩

variable (a b : Q → Raw)

theorem reify_original (left : ∀ q, One (a q)) (right : ∀ q, One (b q))
    {x y : Raw} (hx : One x) (hy : One y)
    (h : GeneratedF (fun q => lift (a q)) (fun q => lift (b q))
      (lift (X := X) x) (lift y)) :
    ∃ p : Bin Q, One p ∧ p.sub a = x ∧ p.sub b = y := by
  obtain ⟨p,one,l,r⟩ := reify _ _ h (old_lift _)
  rw [run_lift] at l r
  exact ⟨p,one,lift_one (one_sub one (fun q _ => left q)) hx l.symm,
    lift_one (one_sub one (fun q _ => right q)) hy r.symm⟩

theorem generate_original (p : Bin Q) (one : One p) :
    GeneratedF (fun q => lift (a q)) (fun q => lift (b q))
      (lift (X := X) (p.sub a)) (lift (p.sub b)) := by
  rw [← run_lift,← run_lift]
  exact generate _ _ p one

end JCA.RationalTransfer
