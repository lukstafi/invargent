import JCA.RationalTrees.Alphabet
import JCA.RationalTransfer.Restrict

namespace JCA.RationalTransfer
open Binary RationalTrees

variable {X V : Type}

theorem original_inj {a b : Bool} (eq : original (X := X) a = original b) : a = b := by
  cases a <;> cases b <;> first | rfl | contradiction

/-- Interpret a finite binary tree in the extended signature. The spare
    constant in the old parser syntax cannot occur on a One tree. -/
def lift (x : Raw) : T X := embed original original_rank (Signature.ground x)

theorem lift_one {x y : Raw} (one : One x) (two : One y)
    (eq : lift (X := X) x = lift y) : x = y := by
  have h := injective _ _ original_inj eq
  simpa only [Signature.back_ground one,Signature.back_ground two] using congrArg Signature.back h

theorem old_lift (x : Raw) : Old (lift (X := X) x) := ⟨_,rfl⟩

theorem old_iff (t : T X) : Old t ↔ ∃ x, One x ∧ t = lift x := by
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨Signature.back z,Signature.one_back _,by rw [lift,Signature.ground_back]⟩
  · rintro ⟨x,_,rfl⟩
    exact old_lift _

@[simp] theorem lift_atom : lift (X := X) .a = atom := by
  unfold lift
  rw [Signature.ground, Signature.atom, embed]
  apply congrArg (Rational.Tree.node _)
  funext i; exact nomatch i

@[simp] theorem lift_fork (l r : Raw) :
    lift (X := X) (.fork l r) = fork (lift l) (lift r) := by
  unfold lift
  rw [Signature.ground, Signature.pair, embed]
  apply congrArg (Rational.Tree.node _)
  funext i
  change embed _ _ (if i.val = 0 then _ else _) = if i.val = 0 then _ else _
  split <;> rfl

theorem fork_inj {l r u v : T X} (eq : fork l r = fork u v) : l = u ∧ r = v := by
  have h := eq_of_heq (Rational.Tree.node.inj eq).2
  exact ⟨congrFun h ⟨0,by change 0 < 2; decide⟩,congrFun h ⟨1,by change 1 < 2; decide⟩⟩

theorem atom_ne_fork (l r : T X) : atom ≠ fork l r := by
  intro eq
  cases (Rational.Tree.node.inj eq).1

def expr (p : Bin V) : Pattern (arity (X := X)) V :=
  Rational.Sound.term original original_rank (Signature.embed p)

def run (v : V → T X) : Bin V → T X
  | .a | .b => atom
  | .hole x => v x
  | .fork l r => fork (run v l) (run v r)

theorem eval_expr (v : V → T X) (p : Bin V) : Rational.eval v (expr p) = run v p := by
  induction p with
  | hole => rfl
  | a | b =>
    unfold expr
    rw [Signature.embed,Rational.Sound.term,Rational.eval,run]
    apply congrArg (Rational.Tree.node _)
    funext i; exact nomatch i
  | fork l r ih jh =>
    unfold expr at *
    rw [Signature.embed,Rational.Sound.term,Rational.eval,run]
    apply congrArg (Rational.Tree.node _)
    funext i
    change Rational.eval v (Rational.Sound.term _ _
      (if i.val = 0 then _ else _)) = if i.val = 0 then _ else _
    split <;> assumption

theorem run_lift (v : V → Raw) (p : Bin V) :
    run (fun x => lift (X := X) (v x)) p = lift (p.sub v) := by
  rw [← eval_expr,expr]
  unfold lift
  rw [eval_embed,Signature.evaluate]

theorem run_const (v : V → T X) (p : Raw) : run v (constTree p) = lift p := by
  unfold constTree
  induction p with
  | hole x => exact x.elim
  | a | b =>
    change atom = _
    exact lift_atom.symm
  | fork l r ih jh =>
    rw [BinaryJCA.Tree.sub,run,lift_fork,ih,jh]

end JCA.RationalTransfer
