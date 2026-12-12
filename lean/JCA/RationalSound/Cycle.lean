import JCA.RationalSound.Transfer

namespace JCA.Rational.Sound

variable {S T X Y : Type} {r : S → Nat} {rank : T → Nat}
    (emb : S → T) (same : ∀ f, rank (emb f) = r f)

namespace Cycle

def arity (b : Bool) := if b then 1 else 0
def alphabet : JCA.Alphabet arity := ⟨.node false Fin.elim0,false,true,by decide⟩

def step (_ : Unit) : Σ f, Fin (arity f) → Unit := ⟨true,fun _ => ()⟩
def loop : Tree arity := Tree.coiter step [()] (by simp) ()
theorem unfold_loop : loop = Tree.node true (fun _ => loop) :=
  Tree.unfold_coiter step [()] (by simp) ()

def x : Pattern arity Unit := .hole ()
def D : Constraint arity Unit := [⟨x,.node true (fun _ => x)⟩]
def C : Constraint arity Unit := [⟨x,.node false Fin.elim0⟩]

theorem no_activation (v : Unit → JCA.Tree arity) : ¬ JCA.Holds D v := by
  intro ok
  have eq := ok _ (List.Mem.head _)
  change v () = JCA.Tree.node true (fun _ => v ()) at eq
  have lt := JCA.Tree.smaller (rank := arity) (g := true) (fun _ => v ()) ⟨0,Nat.zero_lt_one⟩
  exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_eq lt (congrArg JCA.Tree.nodes eq.symm))

/-- Without an active finite witness, finite entailment alone
    does not extend to solutions with cycles. -/
theorem boundary :
    (∀ v, JCA.Holds D v → JCA.Holds C v) ∧
    ∃ w, Holds D w ∧ ¬ Holds C w := by
  refine ⟨fun v h => (no_activation v h).elim,fun _ => loop,?_,?_⟩
  · intro e mem
    obtain rfl := List.mem_singleton.mp mem
    exact unfold_loop
  · intro bad
    have eq := bad _ (List.Mem.head _)
    exact Bool.noConfusion (Tree.node.inj (unfold_loop.symm.trans eq)).1

end Cycle

end JCA.Rational.Sound
