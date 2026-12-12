import JCA.SampleDAG.Classifier

namespace JCA.SampleDAG.Controls
open LinearExamples

def rank (g : Fin 3) := if g = 2 then 2 else 0
theorem arity : ∀ g, rank g ≤ 2 := by decide
def alphabet : Alphabet rank := ⟨.node 0 Fin.elim0,0,1,by decide⟩

def a : Pattern rank String := .node 0 Fin.elim0
def b : Pattern rank String := .node 1 Fin.elim0
def z : Pattern rank String := .hole "z"

def goal : Constraint rank (Fin 2) := [⟨.hole 0,.hole 1⟩]
def Q : DAG.Problem rank 2 2 := ⟨#v[.input 0,.input 1],[],[(0,1)]⟩

theorem represented : Q.Represents [] goal := by
  refine ⟨fun i => .hole i,?_,rfl,rfl⟩
  intro i
  have split : i = 0 ∨ i = 1 := by omega
  rcases split with rfl | rfl <;> rfl

def pair (p q : Pattern rank String) (i : Fin 2) := if i = 0 then p else q

/-- Both the blank and the candidate parameter need different values
    in these two rows. -/
def examples := [pair z a, pair z b]
def rows := examples.map encode
def copy : Scheme rank 2 6 1 := ⟨#v[.input 0],#v[0,0]⟩
def early : DAG.Mask 2 := #v[true,false]
def late : DAG.Mask 2 := #v[false,true]

theorem linear : Independent (Certificate.names 2) examples := by
  intro e h
  rcases List.mem_cons.mp h with rfl | h
  · change ["z"].Nodup; decide
  rcases List.mem_singleton.mp h with rfl
  change ["z"].Nodup
  decide

example : check early Q rows copy := by decide
example : ¬check late Q rows copy := by decide

theorem yes : Prefix (DAG.universal early) [] goal examples :=
  check_sound alphabet represented (B := copy) (by decide)

theorem plain : Plain [] goal examples := by
  obtain ⟨H,E,_,ok,cov⟩ := yes
  exact ⟨H,E,ok,cov⟩

theorem too_late : ¬Prefix (DAG.universal late) [] goal examples := by
  intro yes
  obtain ⟨_,P,fr,ok,_⟩ := (prefix_iff alphabet ..).mp yes
  have same : P 0 = P 1 := by
    apply Pattern.separate alphabet
    intro ρ
    exact (ok ()).2 (fun i => (P i).eval ρ) ⟨ρ,fun _ => rfl⟩ (by simp [Holds]) _ (.head _)
  obtain ⟨x,hx,earlier⟩ := fr 1 rfl
  apply earlier 0 (by decide)
  rw [same,hx]
  exact rfl

def conflict := [pair z a, pair a b]

example : ¬check early Q (conflict.map encode) copy := by decide

theorem no : ¬Prefix (DAG.universal early) [] goal conflict := by
  rintro ⟨H,E,_,ok,cov⟩
  obtain ⟨v,ans,ρ,eq⟩ := cov (pair a b) (by simp [conflict])
  have bad : v 0 = v 1 := (ok ()).2 v ans (by simp [Holds]) _ (.head _)
  rw [eq,eq] at bad
  exact absurd (Tree.node.inj bad).1 (by decide)

def witness : Witness rank 2 6 (bound 2 2 4 2) := ⟨1,copy⟩
def bits := (witnessCode rank 2 6 (bound 2 2 4 2)).pack witness
def test := replay arity early Q rows

example : bits = [true,false,false,false,false,false] := by rfl
example : test bits = (true,8987) := by decide
example : ¬(test (bits.drop 1)).1 := by decide
example : ¬(test (bits ++ [false])).1 := by decide
example : ¬(test [true,false,false,false,true,false,false]).1 := by decide

/-- Both sides use name 0. Distinct namespaces let the blank take a
    and the tuple parameter take b in the same unification. -/
def apart : Scheme rank 2 1 2 := ⟨#v[.node 0 #v[],.input 0],#v[0,1]⟩

example : matchesRow apart (encode (pair z b)).data := by decide

def distinct : Scheme rank 2 0 2 := ⟨#v[.node 0 #v[],.node 1 #v[]],#v[0,1]⟩

example : matchesRow distinct (encode (pair z (.hole "y"))).data := by decide
example : ¬matchesRow distinct (encode (pair z z)).data := by decide

/-- Even the unreachable constructor loop must fail the model test. -/
def cycle : Scheme rank 2 6 2 := ⟨#v[.input 0,.node 2 #v[1,1]],#v[0,0]⟩
example : ¬check early Q rows cycle := by decide

def strict (s : DAG.Bits) := validate arity early Q rows s

example : strict bits = (true,9005) := by decide
example : strict (bits.take 5) = (false,189) := by decide
example : execute arity early Q [] copy = (false,65) := by decide

/-- A repeated blank can have a completion. The classifier still
    rejects the row before looking at any bit of the candidate. -/
def repeated := [encode (pair z z),encode (pair a a)]

example : replay arity early Q repeated bits = (true,9669) := by decide
example (s : DAG.Bits) : validate arity early Q repeated s = (false,18) := by rfl

def fork (p q : Pattern rank String) : Pattern rank String := .node 2 (pair p q)

example : (encode (pair (fork z (.hole "y")) a)).linear := by decide
example : ¬(encode (pair (fork z z) a)).linear := by decide

def empty : DAG.Problem rank 0 0 := ⟨#v[],[],[]⟩
def tiny := replay arity #v[] empty []

example : validate arity #v[] empty [encode (Fin.elim0 : Fin 0 → Pattern rank String)] [false] =
    (true,173) := by decide

example : (tiny [false]).1 := by decide
example (x y : Bool) (tail : DAG.Bits) : tiny (x :: y :: tail) = (false,132) := by rfl

end JCA.SampleDAG.Controls
