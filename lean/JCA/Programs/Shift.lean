import JCA.Programs.Pair

namespace JCA.Programs.Fixed.Pair
open Binary.Signature Branching Pattern

variable {V : Type} (p : Pair V) (xs : Roster V)

/-- Here the blank is on the premise side. -/
def tests (t : T) := HasAnswer (fun i => [p.post t i]) (fun i => [p.pre i])

def up (x : V) : Term (Option V) := hole (some x)
def wrap (xs : Roster V) := list (fun j : xs.Id => up (xs.items.get j))

/-- Move a conclusion L = R[t] to a fresh slot q. In the first row,
    test q = f(R[t],X) and require q = f(L,X), where X packs all old
    variables. In the second row test q = a. -/
def shift : Pair (Option V) where
  pre
    | false => ⟨hole none,fork (p.lhs.sub up) (wrap xs)⟩
    | true => p.other.map up
  lhs := fork ((p.pre false).lhs.sub up) (hole none)
  rhs := .right (reify ((p.pre false).rhs.sub up))
    (.left (p.rhs.map up) (reify (wrap xs)))
  other :=
    ⟨fork ((p.pre true).lhs.sub up) (hole none),fork ((p.pre true).rhs.sub up) leaf⟩

def forget (g : Option V → T) (x : V) := g (some x)

def fill (t : T) (i : Bool) (g : V → T) : T :=
  if i then atom else
    pair ((p.rhs.write t).eval g) ((list fun j : xs.Id => hole (xs.items.get j)).eval g)

theorem eval_fork {H : Type} (l r : Term H) (g : H → T) :
    (fork l r).eval g = pair (l.eval g) (r.eval g) := by
  rw [fork,eval,pair]
  congr 1; funext j; split <;> rfl

theorem pair_inj {l r s t : T} : pair l r = pair s t ↔ l = s ∧ r = t := by
  constructor
  · intro eq
    have h := eq_of_heq (Tree.node.inj eq).2
    exact ⟨congrFun h ⟨0,by decide⟩,congrFun h ⟨1,by decide⟩⟩
  · rintro ⟨rfl,rfl⟩; rfl

theorem list_sub {n : Nat} (f : Fin n → V) :
    (list (fun j => hole (f j))).sub up = list (fun j => up (f j)) := by
  induction n with
  | zero =>
    rw [list,list,leaf,sub]
    congr 1; funext j; exact nomatch j
  | succ n ih =>
    rw [list,list,fork,fork,sub]
    congr 1; funext j
    split
    · rfl
    · exact ih _

theorem eval_wrap (g : Option V → T) :
    (wrap xs).eval g = (list fun j : xs.Id => hole (xs.items.get j)).eval (forget g) := by
  rw [wrap,← list_sub,eval_sub]
  rfl

theorem test_iff (t : T) (i : Bool) (g : Option V → T) :
    Holds [(p.shift xs).post t i] g ↔
      Holds [p.pre i] (forget g) ∧ g none = p.fill xs t i (forget g) := by
  cases i <;>
    simp only [Holds,List.forall_mem_singleton,shift,post,Context.write,embed_reify,
      Context.write_map,show @Context.fork (Option V) = fork from rfl,eval_fork,pair_inj,
      eval_sub,eval,fill,eval_wrap,if_true,Bool.false_eq_true,if_false]
  · rfl
  · have a : (leaf : Term (Option V)).eval g = atom := by
      rw [leaf,eval,atom]
      congr 1; funext j; exact nomatch j
    rw [a]; rfl

theorem requires_iff (t : T) (i : Bool) (g : Option V → T)
    (fixed : g none = p.fill xs t i (forget g)) :
    Holds [(p.shift xs).pre i] g ↔ Holds [p.post t i] (forget g) := by
  cases i with
  | false =>
    simp only [Holds,List.forall_mem_singleton,shift,post,eval_fork,eval_wrap,eval_sub,eval,
      fixed,fill,Bool.false_eq_true,if_false,pair_inj,and_true]
    exact eq_comm
  | true =>
    simp only [Holds,List.forall_mem_singleton,shift,post,Eqn.map,eval_sub]
    rfl

end JCA.Programs.Fixed.Pair
