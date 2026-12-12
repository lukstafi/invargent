import JCA.RationalSearch.Scan

namespace JCA.RationalSearch.Examples

def rank (f : Bool) := if f then 2 else 0
def L : RationalWire.Alphabet rank := ⟨false,rfl,true,rfl⟩
def A := alphabet L
def letters : Cover Bool := ⟨[false,true],by intro b; cases b <;> simp⟩
def names : Cover Unit := ⟨[()],by simp⟩

abbrev Term (V : Type) := Pattern rank V
def u : Term Unit := .hole ()
def loop : RationalWire.Plain rank Unit :=
  ⟨fun _ => ⟨u,u⟩,fun _ => ⟨u,L.pair u u⟩⟩

/-- At stage one, the first candidate is a free parameter and the
    next a constant. Only a cyclic state can witness this answer. -/
def seek (P : RationalWire.Plain rank Unit) (k : Nat) :=
  fastStage A (fun b => [P.D b]) (fun b => [P.C b]) letters names k

#guard (seek loop 0).isSome == false
#guard (seek loop 1).isSome
#guard (scan letters names L loop 1).isSome
#guard (scan letters names L loop 4).isSome

def x : Term (Fin 3) := .hole 0
def y : Term (Fin 3) := .hole 1
def z : Term (Fin 3) := .hole 2
abbrev System := Constraint rank (Fin 3)

/-- Two cycles with different periods generate the same tree,
    including when the common right child is a free parameter. -/
def cycles : System :=
  [⟨x,L.pair x z⟩,⟨y,L.pair (L.pair y z) z⟩]

#guard fastTest A cycles [⟨x,y⟩]
#guard !fastTest A cycles [⟨x,z⟩]
#guard !fastTest A [⟨x,L.pair x y⟩,⟨z,L.pair z L.atom⟩] [⟨x,z⟩]
#guard !fastTest A [⟨x,L.pair y z⟩,⟨x,L.pair L.atom z⟩,⟨y,L.pair L.atom z⟩] []

def impossible : RationalWire.Plain rank Unit :=
  ⟨fun _ => ⟨u,L.atom⟩,fun _ => ⟨u,L.pair u u⟩⟩

#guard !(scan letters names L impossible 1).isSome

theorem rejected : ¬ impossible.Yes := by
  rintro ⟨B,E,h⟩
  obtain ⟨v,w,sat⟩ := (h false).1
  have bad := (h false).2 v w sat
  have e := sat _ (.head _)
  have f := bad _ (.head _)
  have eq := e.symm.trans (show v () = _ from f)
  exact Bool.noConfusion (Rational.Tree.node.inj eq).1

theorem never (n : Nat) : (seek impossible n).isSome = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  apply rejected
  exact (fast_iff A _ _ letters names).mp ⟨n,h⟩

end JCA.RationalSearch.Examples
