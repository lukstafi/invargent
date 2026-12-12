import JCA.Programs.Correspondence
import JCA.Programs.Monadic

namespace JCA.Programs.Replays
open Pattern

/-- false and true distinguish A from B, and F from M. -/
inductive Letter
  | constant (i : Bool)
  | binary (i : Bool)

def rank : Letter → Nat
  | .constant _ => 0
  | .binary _ => 2

def alphabet : Roster Letter :=
  ⟨[.constant false,.constant true,.binary false,.binary true],
    by rintro ((_ | _) | (_ | _)) <;> simp,by simp⟩

variable {X H : Type}

def atom (i : Bool) : Pattern rank X := node (.constant i) (fun j => nomatch j)

def fork (i : Bool) (l r : Pattern rank X) : Pattern rank X :=
  node (.binary i) (fun j => if j.val = 0 then l else r)

variable (P : Program rank X)

def a (i : Bool) : P.Ty := .node (.original (.constant i)) (fun j => nomatch j)

def f (i : Bool) (l r : P.Ty) : P.Ty :=
  .node (.original (.binary i)) (fun j => if j.val = 0 then l else r)

def app (i : Bool) (l r : P.Term H) : P.Term H :=
  .node (.original (.binary i)) (fun j => if j.val = 0 then l else r)

@[simp] theorem hole_eval (x : H) (g : H → P.Ty) :
    (P.extend.term (hole x)).eval g = g x := rfl

@[simp] theorem atom_eval (i : Bool) (g : H → P.Ty) :
    (P.extend.term (atom i)).eval g = a P i := by
  simp only [Program.extend,atom,Branching.Frames.term,sub,eval,a]
  congr 1; funext j; exact nomatch j

@[simp] theorem fork_eval (i : Bool) (l r : Pattern rank H) (g : H → P.Ty) :
    (P.extend.term (fork i l r)).eval g =
      f P i ((P.extend.term l).eval g) ((P.extend.term r).eval g) := by
  simp only [fork,Program.extend,Branching.Frames.term,sub,eval,f]
  congr 1; funext j; split <;> rfl

@[simp] theorem app_eval (i : Bool) (l r : P.Term H) (g : H → P.Ty) :
    (app P i l r).eval g = f P i (l.eval g) (r.eval g) := by
  rw [app,eval,f]
  congr 1; funext j; split <;> rfl

@[simp] theorem f_inj {i : Bool} {l r s t : P.Ty} :
    f P i l r = f P i s t ↔ l = s ∧ r = t := by
  constructor
  · intro h
    have e := eq_of_heq (Tree.node.inj h).2
    exact ⟨congrFun e ⟨0,by simp [Program.rank,rank]⟩,
      congrFun e ⟨1,by simp [Program.rank,rank]⟩⟩
  · rintro ⟨rfl,rfl⟩; rfl

theorem left_lt (i : Bool) (l r : P.Ty) : l.nodes < (f P i l r).nodes :=
  Tree.smaller (rank := P.rank) (g := .original (.binary i))
    (fun j => if j.val = 0 then l else r) ⟨0,by simp [Program.rank,rank]⟩

theorem right_lt (i : Bool) (l r : P.Ty) : r.nodes < (f P i l r).nodes :=
  Tree.smaller (rank := P.rank) (g := .original (.binary i))
    (fun j => if j.val = 0 then l else r) ⟨1,by simp [Program.rank,rank]⟩

theorem roots : a P false ≠ a P true := fun h => by cases (Tree.node.inj h).1

end JCA.Programs.Replays
