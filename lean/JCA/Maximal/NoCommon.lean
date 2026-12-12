import JCA.Maximal.Single

namespace JCA.Maximal.Single
open Pattern Branching

variable {S X Y : Type} {r : S → Nat} (kit : Padding r) [DecidableEq S]

@[simp] theorem lgg_null : lgg (kit.null : Pattern r X) (kit.null : Pattern r Y) = kit.null := by
  rw [Padding.null,Padding.null,lgg_node,Padding.null]
  congr 1
  funext i
  exact (kit.zeroElim i).elim

@[simp] theorem lgg_pair (x y : Pattern r X) (u v : Pattern r Y) :
    lgg (kit.pair x y) (kit.pair u v) = kit.pair (lgg x u) (lgg y v) := by
  rw [Padding.pair,Padding.pair,lgg_node,Padding.pair]
  congr 1
  funext i
  split
  · rfl
  · split
    · rfl
    · exact lgg_null _

theorem lgg_chain (m k : Nat) (p : Pattern r X) (q : Pattern r Y) :
    lgg (chain kit m p) (chain kit (m+k) q) =
      chain kit m (lgg p (chain kit k q)) := by
  induction m with
  | zero => rw [Nat.zero_add]; rfl
  | succ m ih => rw [Nat.succ_add,chain,chain,lgg_pair,lgg_null,ih,chain]

/-- The second component is bare at z. At the two shorter chain
    endpoints it still has a constructor. -/
def bad : Disagreement r Unit Unit → Tree r
  | (_, .hole _) => f kit (a kit) (a kit)
  | (_, .node ..) => a kit

theorem bad_X (m k : Nat) :
    (join (Q kit m) (Q kit (m+(k+1))) 0).eval (bad kit) = pad kit m (a kit) := by
  change (lgg (chain kit m kit.null) (chain kit (m+(k+1)) kit.null)).eval (bad kit) = _
  rw [lgg_chain,eval_chain,chain,Padding.null,Padding.pair,lgg,dif_neg (show kit.f ≠ kit.a from Ne.symm kit.alphabet.diff)]
  rfl

theorem bad_Y (m k : Nat) :
    (join (Q kit m) (Q kit (m+(k+1))) 1).eval (bad kit) =
      f kit (a kit) (pad kit m (a kit)) := by
  change (lgg (kit.pair kit.null (chain kit m (hole ())))
    (kit.pair kit.null (chain kit (m+(k+1)) (hole ())))).eval (bad kit) = _
  rw [lgg_pair,lgg_null,eval_pair,eval_null,lgg_chain,eval_chain,chain]
  rfl

theorem counterexample (m k : Nat) :
    ∃ g, inst (join (Q kit m) (Q kit (m+(k+1)))) g ∧
      Holds (D kit ()) g ∧ ¬ Holds (C kit ()) g := by
  refine ⟨_,⟨bad kit,fun _ => rfl⟩,?_,?_⟩
  · rw [premise,bad_X,bad_Y]
  · rw [conclusion]
    exact different kit

omit [DecidableEq S] in
theorem unique_seed {R : Public r 3} (ok : Admissible U (D kit) (C kit) R)
    {m n : Nat} (left : Above R (inst (Q kit m))) (right : Above R (inst (Q kit n))) : m = n := by
  classical
  obtain ⟨_,T,rfl⟩ := ok.pattern kit.alphabet
  have no {i j : Nat} (lt : i < j) (hi : Above (inst T) (inst (Q kit i)))
      (hj : Above (inst T) (inst (Q kit j))) : False := by
    have both := (join_iff kit.alphabet T _ _).mpr ⟨hi,hj⟩
    rw [show j = i + ((j-i-1)+1) by omega] at both
    obtain ⟨g,h,d,c⟩ := counterexample kit i (j-i-1)
    exact c ((ok.2 ()).2 g (both g h) d)
  have h₁ : ¬ m < n := fun h => no h left right
  have h₂ : ¬ n < m := fun h => no h right left
  omega

end JCA.Maximal.Single
