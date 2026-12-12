import JCA.LocalSlots.Machine

namespace JCA.LocalSlots
open Programs Pattern Branching

variable {S X Y H Z : Type} {r : S → Nat}

def stream (P : Program r X) [∀ i, DecidableEq (P.β i)] [∀ i, DecidableEq (P.γ i)] :=
  P.xs.items.map (profile P)

/-- A finite-state recognizer reading the profile stream from right
    to left. The transition is defined even on unrealizable profiles. -/
structure Reader (r : S → Nat) where
  State : Type
  states : List State
  all : ∀ s, s ∈ states
  start : State
  step : Profile r → State → State
  finish : State → Bool

namespace Reader

variable (R : Reader r)

def scan (w : List (Profile r)) := w.foldr R.step R.start

def run (w : List (Profile r)) := R.finish (R.scan w)

def Recognizes (d : Nat) :=
  ∀ {X : Type} (P : Program r X) [∀ i, DecidableEq (P.β i)] [∀ i, DecidableEq (P.γ i)],
    Restricted.NoCross P → Restricted.Bounded P d → Clear P →
    (R.run (stream P) = true ↔ HasPrefixAnswer P.univ P.premise P.conclusion)

theorem swap {u v : List (Profile r)} (h : R.scan u = R.scan v)
    (w : List (Profile r)) : R.run (w ++ u) = R.run (w ++ v) := by
  unfold scan at h
  rw [run,run,scan,scan,List.foldr_append,List.foldr_append,h]

end Reader

namespace Linear
open Restricted

def Recognizes (R : Reader r) (d : Nat) :=
  ∀ {X : Type} (P : Program r X) [∀ i, DecidableEq (P.β i)] [∀ i, DecidableEq (P.γ i)],
    Independent P → Bounded P d → Clear P →
    (R.run (stream P) = true ↔ HasPrefixAnswer P.univ P.premise P.conclusion)

end Linear

theorem Reader.linear {R : Reader r} {d : Nat} (h : R.Recognizes d) : Linear.Recognizes R d :=
  fun P _ _ lin => h P (Restricted.independent_apart P lin)

namespace Machine

variable [DecidableEq S] (table : List (Packet r))

def reader : Reader r where
  State := State table
  states := states table
  all := enumerable table
  start := initial table
  step := step table
  finish s := table.any (test table s)

theorem recognizes {d : Nat} (syms : Roster S) (B : Basis r d table) :
    (reader table).Recognizes d := by
  intro X P db dg sep ht h
  have agree := (agrees table P).trans (pick_raw P B sep ht syms)
  rw [run,(clear_iff P).mpr h,Bool.true_and] at agree
  simp only [Reader.run,Reader.scan,stream,List.foldr_map]
  exact agree

omit [DecidableEq S] in
theorem finite_reader (r : S → Nat) (syms : Roster S) (d : Nat) :
    ∃ R : Reader r, R.Recognizes d := by
  classical
  obtain ⟨xs,B⟩ := finite_basis r syms d
  exact ⟨reader xs,recognizes xs syms B⟩

end Machine
end JCA.LocalSlots
