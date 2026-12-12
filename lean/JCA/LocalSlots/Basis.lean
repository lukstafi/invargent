import JCA.LocalSlots.Packet

namespace JCA.LocalSlots
open Programs Pattern Branching

variable {S X Y H Z : Type} {r : S → Nat}

/-- A witness of an arbitrary finite source program in this class.
    The compiled packet forgets all types and proofs in this record. -/
structure Seed (r : S → Nat) (d : Nat) where
  X : Type
  P : Program r X
  db : ∀ i, DecidableEq (P.β i)
  dg : ∀ i, DecidableEq (P.γ i)
  apart : Restricted.NoCross P
  shallow : Restricted.Bounded P d
  q : X → P.Term Nat
  yes : Restricted.Accept P q

namespace Seed
variable {d : Nat} (s : Seed r d)

attribute [local instance] Decision.termEq

def kit := @packet _ _ _ s.P s.db s.dg s.q

def key := @profile _ _ _ s.P s.db s.dg

variable [DecidableEq S]

def number (i : Profile r) := count s.P.xs.items s.key i

def below (s t : Seed r d) := ∀ i, More (s.number i) (t.number i)

omit [DecidableEq S] in
theorem hit (syms : Roster S) (x : s.X) : s.key x ∈ catalog r syms d :=
  @finite _ _ r syms d s.P s.db s.dg s.shallow x

theorem zero (syms : Roster S) (i : Profile r) (absent : i ∉ catalog r syms d) :
    s.number i = 0 := by
  rw [number,missing]
  intro h
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
  exact absent (s.hit syms x)

theorem spread (syms : Roster S) (f : Nat → Seed r d) :
    ∃ a b, a < b ∧ (f a).below (f b) := by
  obtain ⟨g,up,h⟩ := Dickson.sequence (catalog r syms d) (fun n => (f n).number)
  refine ⟨g 0,g 1,up 0 1 (Nat.zero_lt_succ _),fun i => ?_⟩
  by_cases mem : i ∈ catalog r syms d
  · exact h 0 1 (Nat.zero_lt_succ _) _ mem
  rw [More,(f (g 0)).zero syms i mem,(f (g 1)).zero syms i mem]
  exact ⟨Nat.le_refl _,fun _ => rfl⟩

theorem fits {t : Seed r d} (h : s.below t) :
    @applicable _ _ _ _ t.P t.db t.dg s.kit = true :=
  (@applicable_iff _ _ _ _ s.P s.db s.dg _ t.P t.db t.dg s.q).mpr h

end Seed

def Basis [DecidableEq S] (r : S → Nat) (d : Nat) (table : List (Packet r)) :=
  (∀ entry ∈ table, ∃ s : Seed r d, entry = s.kit) ∧
  ∀ s : Seed r d, ∃ entry ∈ table, @applicable _ _ _ _ s.P s.db s.dg entry = true

/-- There is one finite table for each fixed set of declarations'
    index symbols and height bound. The proof does not compute the table. -/
theorem finite_basis [DecidableEq S] (r : S → Nat) (syms : Roster S) (d : Nat) :
    ∃ table, Basis r d table := by
  obtain ⟨xs,h⟩ := Dickson.basis (@Seed.below _ r d _) (Seed.spread syms)
  refine ⟨xs.map Seed.kit,?_,?_⟩
  · intro e mem
    obtain ⟨s,_,eq⟩ := List.mem_map.mp mem
    exact ⟨s,eq.symm⟩
  · intro s
    obtain ⟨t,mem,u⟩ := h s
    exact ⟨t.kit,List.mem_map.mpr ⟨_,mem,rfl⟩,t.fits u⟩

end JCA.LocalSlots
