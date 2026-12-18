import JCA.Designated.TwoCalls
import JCA.BinarySignature

namespace JCA.Designated.Tracks.Binary
open Pattern

abbrev rank := JCA.Binary.Signature.arity

abbrev T := Tree rank

def a : T := .node false Fin.elim0

def f (x y : T) : T := .node true fun i => if i.val = 0 then x else y

theorem first {x y z t} (eq : f x y = f z t) : x = z :=
  congrFun (eq_of_heq (Tree.node.inj eq).2) ⟨0,by decide⟩

variable {X : Type}

structure Columns (L R : X → T) : Prop where
  big : ∀ x y, (R x).nodes < (L y).nodes
  data : ∀ x, ∃ t, L x = f a t
  marker : ∀ x, ∃ u v t, R x = f (f u v) t

variable {L R : X → T} (h : Columns L R)
include h

theorem literal {q : Pattern rank X} {i} (e : q.eval L = R i) (v : X → T) :
    q.eval v = R i := by
  rw [← e]
  apply congr_eval
  intro y occ
  have le := occurs_size occ L
  rw [e] at le
  exact (Nat.not_le_of_lt (h.big i y) le).elim

theorem atom {q : Pattern rank X} (e : q.eval L = a) (v : X → T) : q.eval v = a := by
  cases q with
  | hole x =>
    obtain ⟨u,hit⟩ := h.data x
    rw [eval,hit] at e
    cases e
  | node b args =>
    cases b with
    | true => cases e
    | false =>
      rw [eval,a]
      exact congrArg _ (funext fun i => Fin.elim0 i)

theorem bare {p : Pattern rank X} {i} {v : X → T}
    (l : p.eval L = L i) (r : p.eval v = R i) : ∃ x, p = hole x := by
  cases p with
  | hole x => exact ⟨x,rfl⟩
  | node g args =>
    obtain ⟨t,left⟩ := h.data i
    obtain ⟨x,y,z,right⟩ := h.marker i
    cases g with
    | false => cases l.trans left
    | true =>
      let j : Fin (rank true) := ⟨0,by decide⟩
      have leftChild : (args j).eval L = a :=
        congrFun (eq_of_heq (Tree.node.inj (l.trans left)).2) j
      have rightChild : (args j).eval v = f x y :=
        congrFun (eq_of_heq (Tree.node.inj (r.trans right)).2) j
      rw [atom h leftChild v] at rightChild
      cases rightChild

/-- A root disagreement of the *first children* suffices, even when
    both probes have the same binary root and there is only one atom. -/
theorem probe {p q : Pattern rank X} {i} {v : X → T}
    (l : p.eval L = L i) (r : q.eval L = R i) (same : p.eval v = q.eval v) :
    ∃ x, L x = L i ∧ v x = R i := by
  have e := same.trans (literal h r v)
  obtain ⟨x,rfl⟩ := bare h l e
  exact ⟨x,l,e⟩

end JCA.Designated.Tracks.Binary
