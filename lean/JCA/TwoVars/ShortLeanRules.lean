import JCA.TwoVars.ShortSystem

namespace JCA.TwoVars.ShortLean
open Chains TwoRigid

variable {C S : Type}

def test (c : C) : Raw C S := .leaf (.test false c)
def port (b : Bool) (c : C) : Raw C S := .leaf (.emit b c)
def state (s : S) : Raw C S := .leaf (.check false s)

variable (P : Spec C S)

/-- The left side identifies only disjoint triples of constants. -/
def aliases : List (Hyp (Symbol C S)) :=
  P.machine.constants.items.flatMap fun c =>
    [(port false c,test c),(port true c,test c)]

def leaves : List (Hyp (Symbol C S)) :=
  P.machine.constants.items.flatMap fun c =>
    [(test c,state (P.machine.leaf c)),
     (port false c,dst false (P.view false c)),
     (port true c,dst false (P.view true c))]

def transitions : List (Hyp (Symbol C S)) :=
  P.machine.states.items.flatMap fun s => P.machine.states.items.map fun t =>
    (.fork (state s) (state t),state (P.machine.fork s t))

def rules (side : Bool) := if side then leaves P ++ transitions P else aliases P

theorem left_rules (e : Hyp (Symbol C S)) :
    e ∈ rules P false ↔ ∃ c b, e = (port b c,test c) := by
  simp [rules,aliases,P.machine.constants.complete,Bool.exists_bool]

theorem right_rules (e : Hyp (Symbol C S)) :
    e ∈ rules P true ↔
    (∃ c, e = (test c,state (P.machine.leaf c)) ∨
      ∃ b, e = (port b c,dst false (P.view b c))) ∨
    (∃ s t, e = (.fork (state s) (state t),state (P.machine.fork s t))) := by
  simp [rules,leaves,transitions,P.machine.constants.complete,P.machine.states.complete,
    Bool.exists_bool,eq_comm]

/-- Every retained rule preserves the original reading. Passing to
    the smaller system therefore cannot introduce a false positive. -/
theorem valid (b : Bool) (e : Hyp (Symbol C S)) (h : e ∈ rules P b) :
    TwoVars.read P b e.1 = TwoVars.read P b e.2 := by
  cases b with
  | false =>
    obtain ⟨c,b,rfl⟩ := (left_rules P e).mp h
    rfl
  | true =>
    rcases (right_rules P e).mp h with ⟨c,rfl|⟨b,rfl⟩⟩|⟨s,t,rfl⟩
    · rfl
    · exact (erase_output b (P.view b c)).trans (TwoVars.read_dst P true _).symm
    · simp [TwoVars.read,Spec.read,state,Spec.join,Spec.right,Spec.atom,erase,inject,merge]

theorem weaken {b : Bool} {s t : Raw C S} (h : Equates (rules P b) s t) :
    Equates (TwoVars.rules P b) s t := by
  induction h with
  | refl => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih jh => exact .trans ih jh
  | fork _ _ ih jh => exact .fork ih jh
  | hyp e he => exact (TwoVars.equates_iff P b ..).mpr (valid P b e he)

def source (t : Data C) : Raw C S := inject (.test false) t

theorem check (t : Data C) :
    Equates (rules P true) (source t) (state (P.machine.eval t)) := by
  induction t with
  | leaf c =>
    exact .hyp _ ((right_rules P _).mpr (.inl ⟨c,.inl rfl⟩))
  | fork l r ih jh =>
    refine .trans (.fork ih jh) ?_
    exact .hyp _ ((right_rules P _).mpr (.inr ⟨P.machine.eval l,P.machine.eval r,rfl⟩))

theorem emit {t u : Data C} (h : Picks P t u) :
    ∃ e, Equates (rules P false) e (source t) ∧ Equates (rules P true) e (dst false u) := by
  induction h with
  | leaf b c =>
    exact ⟨port b c,.hyp _ ((left_rules P _).mpr ⟨c,b,rfl⟩),
      .hyp _ ((right_rules P _).mpr (.inl ⟨c,.inr ⟨b,rfl⟩⟩))⟩
  | fork _ _ ih jh =>
    obtain ⟨l,a,c⟩ := ih
    obtain ⟨r,b,d⟩ := jh
    exact ⟨.fork l r,.fork a b,.fork c d⟩

end JCA.TwoVars.ShortLean
