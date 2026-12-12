import JCA.Tiling.Maps

namespace JCA.Tiling
open TwoObservations TwoObservations.Tree

variable {X Y S T E C A B : Type}

abbrev Ground := Tree Empty

/-- Generic equality is tested on all finite ground instances. -/
theorem separate {p q : Tree X} (same : ∀ f : X → Ground, observe f p = observe f q) :
    p = q := by
  classical
  induction p generalizing q with
  | atom =>
    cases q with
    | atom => rfl
    | label _ => have := same fun _ => .fork .atom .atom; cases this
    | fork => have := same fun _ => .atom; cases this
  | label x =>
    cases q with
    | atom => have := same fun _ => .fork .atom .atom; cases this
    | fork => have := same fun _ => .atom; cases this
    | label y =>
      by_cases h : y = x
      · rw [h]
      · have := same fun z => if z = x then .atom else .fork .atom .atom
        simp [observe,h] at this
  | fork l r ih jh =>
    cases q with
    | atom | label => have := same fun _ => .atom; cases this
    | fork a b =>
      rw [ih (q := a) (fun f => (Tree.fork.inj (same f)).1),
          jh (q := b) (fun f => (Tree.fork.inj (same f)).2)]

namespace Net
variable (N : Net S T E C A B)

/-- The shallow form of the register equations. Each doubling uses
    just the preceding register, irrespective of the depth. -/
def rule (row : Bool) : N.Input → Tree N.Input
  | .reg k j ⟨n+1,lt⟩ =>
    let prior := Input.reg k j ⟨n, Nat.lt_of_succ_lt lt⟩
    if row = k.side then .label (.reg k j ⟨n+1,lt⟩) else .fork (.label prior) (.label prior)
  | h => N.view row h

def Premise (row : Bool) (v : N.Input → Tree X) :=
  ∀ h, v h = observe v (N.rule row h)

def finalReg (k : Id N) (j : Bool) : N.Input :=
  .reg k j ⟨N.depth k,Nat.lt_succ_self _⟩

theorem premise_iff (row : Bool) (v : N.Input → Tree X) :
    N.Premise row v ↔ ∀ h, v h = observe v (N.view row h) := by
  constructor
  · intro p h
    cases h with
    | reg k j n =>
      obtain ⟨n,lt⟩ := n
      induction n with
      | zero => exact p _
      | succ n ih =>
        have a := p (.reg k j ⟨n+1,lt⟩)
        rw [rule] at a
        rw [view]
        split
        · rfl
        · rename_i ne
          have b := ih (Nat.lt_of_succ_lt lt)
          simp only [view,ne,if_false] at b
          simpa only [ne,if_false,observe,b,perfect] using a
    | _ => exact p _
  · intro p h
    cases h with
    | reg k j n =>
      obtain ⟨n,lt⟩ := n
      cases n with
      | zero => exact p _
      | succ n =>
        have a := p (.reg k j ⟨n+1,lt⟩)
        have b := p (.reg k j ⟨n,Nat.lt_of_succ_lt lt⟩)
        rw [rule]
        by_cases eq : row = k.side
        · simp [eq,observe]
        · simp only [view,eq,if_false] at a b
          simp only [eq,if_false,observe,b,a,perfect]
    | _ => exact p _

theorem view_marker (row : Bool) (k : Id N) (j : Bool) :
    N.view row (N.marker k j) = .label (N.marker k j) := by
  simp [view,marker,perfect]

theorem view_perfect (row : Bool) (k : Id N) (j : Bool) (d : Nat) :
    observe (N.view row) (perfect (N.marker k j) d) = perfect (N.marker k j) d := by
  induction d <;> simp_all [perfect,observe,view_marker]

theorem view_fixed (row : Bool) (h : N.Input) :
    observe (N.view row) (N.view row h) = N.view row h := by
  cases h with
  | raw => rfl
  | reg k j n =>
    by_cases eq : row = k.side
    · simp [view,eq,observe]
    · rw [view,if_neg eq,N.view_perfect]
  | check k j c ok =>
    rw [view]
    split
    · rfl
    · exact N.view_marker ..
  | transfer e a ok b =>
    cases row <;> cases b <;> try rfl
    change observe _ (N.mapped e a) = N.mapped e a
    unfold mapped
    split <;> rfl

theorem instantiate (row : Bool) (f : N.Input → Tree X) :
    N.Premise row (fun h => observe f (N.view row h)) := by
  rw [premise_iff]
  intro h
  rw [← observe_comp,view_fixed]

/-- Structural equations on target arrays and individual tile colors
    are written in the second conclusion. -/
abbrev Expr (_N : Net S T E C A B) := Tree (T ⊕ (C × B))
abbrev Facts := N.Expr → N.Expr → Prop

def read (v : N.Input → Tree X) (targets : T → Tree X) : T ⊕ C × B → Tree X
  | .inl t => targets t
  | .inr (c,b) => v (.raw (.target c b))

def Holds (F : N.Facts) (v : N.Input → Tree X) (targets : T → Tree X) :=
  ∀ p q, F p q → observe (N.read v targets) p = observe (N.read v targets) q

structure Output (X : Type) where
  check : Id N → Bool → Tree X
  transfer : E → Bool → Tree X

variable {N}

def Output.sub (o : N.Output X) (f : X → Tree Y) : N.Output Y where
  check k j := observe f (o.check k j)
  transfer e b := observe f (o.transfer e b)

def Output.targets (o : N.Output X) (t : T) := o.check (.target t) false

theorem Output.comp (o : N.Output X) (f : X → Tree Y) (g : Y → Tree Empty) :
    (o.sub f).sub g = o.sub (fun x => observe g (f x)) := by
  simp [sub,observe_comp]

variable (N)

structure Conclusion (F : N.Facts) (row : Bool) (v : N.Input → Tree X)
    (o : N.Output X) : Prop where
  check : ∀ k j, o.check k j = if row = k.side then o.check k false else v (N.finalReg k j)
  transfer : ∀ e b, o.transfer e b =
    if row then o.check (N.dest e b) false else o.check (.privateCopy e) false
  structureEq : row = true → N.Holds F v o.targets

variable {N} {F : N.Facts}

theorem observe_read (v : N.Input → Tree X) (o : N.Output X) (f : X → Tree Y) (p : N.Expr) :
    observe (N.read (fun h => observe f (v h)) (o.sub f).targets) p =
      observe f (observe (N.read v o.targets) p) := by
  rw [observe_comp]
  congr 1
  funext a
  rcases a with t|⟨c,b⟩ <;> rfl

theorem Conclusion.sub {row : Bool} {v : N.Input → Tree X} {o : N.Output X}
    (c : N.Conclusion F row v o) (f : X → Tree Y) :
    N.Conclusion F row (fun h => observe f (v h)) (o.sub f) where
  check k j := by
    have eq := congrArg (observe f) (c.check k j)
    simpa only [apply_ite, Output.sub] using eq
  transfer e b := by
    have eq := congrArg (observe f) (c.transfer e b)
    simpa only [apply_ite, Output.sub] using eq
  structureEq rowEq p q mem := by
    rw [observe_read,observe_read,c.structureEq rowEq p q mem]

theorem generic {v : N.Input → Tree N.Input} {o : N.Output N.Input} {row : Bool}
    (all : ∀ f : N.Input → Ground, N.Conclusion F row (fun h => observe f (v h)) (o.sub f)) :
    N.Conclusion F row v o where
  check k j := by
    apply separate
    intro f
    simpa only [apply_ite,Output.sub] using (all f).check k j
  transfer e b := by
    apply separate
    intro f
    simpa only [apply_ite,Output.sub] using (all f).transfer e b
  structureEq on p q mem := by
    apply separate
    intro f
    rw [← observe_read,← observe_read]
    exact (all f).structureEq on p q mem

variable (N)
def Relevant (F : N.Facts) (o : N.Output N.Input) :=
  ∀ row (v : N.Input → Ground), N.Premise row v → N.Conclusion F row v (o.sub v)

def Tests (F : N.Facts) (o : N.Output N.Input) :=
  ∀ row, N.Conclusion F row (N.view row) (o.sub (N.view row))

theorem relevant_iff (F : N.Facts) (o : N.Output N.Input) :
    N.Relevant F o ↔ N.Tests F o := by
  constructor
  · intro rel row
    apply generic
    intro f
    rw [Output.comp]
    exact rel row _ (N.instantiate row f)
  · intro tests row v p
    have eq : v = fun h => observe v (N.view row h) := funext ((N.premise_iff row v).mp p)
    have h := (tests row).sub v
    rw [Output.comp, ← eq] at h
    exact h

end Net
end JCA.Tiling
