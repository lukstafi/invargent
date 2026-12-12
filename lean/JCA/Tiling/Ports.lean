import «round-46-probes»

/- For the two compatible premises in the FSCD appendix.
   False is the first observation, true the second. Source and target
   arrays live on the right. Every transfer has its own left alphabet. -/
namespace JCA.Tiling
open TwoObservations TwoObservations.Tree

variable {S T E C A B : Type}

inductive Image (B : Type) where
  | one (x : B)
  | pair (x y : B)

/-- The source arrays contain letters of A (in applications pairs of
    tiles). Target arrays contain letters of B. Sharing a target alphabet
    C allows structural comparisons of distinct target arrays. -/
structure Net (S T E C A B : Type) where
  source : E → S
  target : E → T
  alphabet : T → C
  sourceDepth : S → Nat
  targetDepth : T → Nat
  allowed : S → A → Prop
  image : E → A → Image B

inductive ArrayId (S T E : Type) where
  | source (s : S)
  | target (t : T)
  | privateCopy (e : E)

inductive Color (S E C A B : Type) where
  | source (s : S) (a : A)
  | target (c : C) (b : B)
  | privateCopy (e : E) (a : A)

abbrev Id (_N : Net S T E C A B) := ArrayId S T E
abbrev Ink (_N : Net S T E C A B) := Color S E C A B

def ArrayId.side : ArrayId S T E → Bool
  | .source _ | .target _ => true
  | .privateCopy _ => false

namespace Net
variable (N : Net S T E C A B)

def depth : Id N → Nat
  | .source s => N.sourceDepth s
  | .target t => N.targetDepth t
  | .privateCopy e => N.sourceDepth (N.source e)

def permits : Id N → Ink N → Prop
  | .source s, .source r a => s = r ∧ N.allowed s a
  | .target t, .target c _ => N.alphabet t = c
  | .privateCopy e, .privateCopy f a => e = f ∧ N.allowed (N.source e) a
  | _, _ => False

/-- Every input is available to every strategy, including the raw
    names and the intermediate doubling registers. Register 0 is the probe. -/
inductive Input where
  | raw (c : Ink N)
  | reg (k : Id N) (j : Bool) (n : Fin (N.depth k + 1))
  | check (k : Id N) (j : Bool) (c : Ink N) (ok : N.permits k c)
  | transfer (e : E) (a : A) (ok : N.allowed (N.source e) a) (mapIt : Bool)

def marker (k : Id N) (j : Bool) : N.Input := .reg k j ⟨0,Nat.zero_lt_succ _⟩

def paint (e : E) (b : B) : Tree N.Input :=
  .label (.raw (.target (N.alphabet (N.target e)) b))

def mapped (e : E) (a : A) : Tree N.Input :=
  match N.image e a with
  | .one x => N.paint e x
  | .pair x y => .fork (N.paint e x) (N.paint e y)

def view (row : Bool) : N.Input → Tree N.Input
  | .raw c => .label (.raw c)
  | .reg k j n =>
    if row = k.side then .label (.reg k j n) else perfect (N.marker k j) n.val
  | .check k j c _ =>
    if row = k.side then .label (.raw c) else .label (N.marker k j)
  | .transfer e a _ mapIt =>
    if row then
      if mapIt then N.mapped e a else .label (.raw (.source (N.source e) a))
    else .label (.raw (.privateCopy e a))

def color (k : Id N) : N.Input → Prop
  | .raw c => N.permits k c
  | _ => False

def registers (k : Id N) (j : Bool) : N.Input → Prop
  | .reg l i _ => k = l ∧ j = i
  | _ => False

variable {N}

theorem perfect_inj {x y : N.Input} {n m : Nat}
    (h : perfect x n = perfect y m) : x = y ∧ n = m := by
  induction n generalizing m with
  | zero => cases m <;> simp_all [perfect]
  | succ n ih =>
    cases m with
    | zero => cases h
    | succ m =>
      have a := ih (Tree.fork.inj h).1
      exact ⟨a.1,congrArg Nat.succ a.2⟩

theorem not_raw (c : Ink N) (k : Id N) (j : Bool) (n : Nat) :
    label (.raw c) ≠ perfect (N.marker k j) n := by
  cases n <;> simp [perfect,marker]

theorem not_map (e : E) (a : A) (k : Id N) (j : Bool) (n : Nat) :
    N.mapped e a ≠ perfect (N.marker k j) n := by
  unfold mapped
  split
  · exact not_raw _ _ _ _
  · cases n with
    | zero => intro h; cases h
    | succ n => exact fun h => not_raw _ _ _ _ (Tree.fork.inj h).1

/-- All shortcuts in a shape test leave a private register on the
    storage side. No transfer port can stand for a subtree of the test. -/
theorem classify (k : Id N) (j : Bool) (h : N.Input) (n : Nat)
    (eq : N.view (!k.side) h = perfect (N.marker k j) n) :
    WithRegisters (N.color k) (N.registers k j) n (N.view k.side h) := by
  cases h with
  | raw c => exact (not_raw _ _ _ _ eq).elim
  | reg l i r =>
    rw [view] at eq
    split at eq
    · have same := (perfect_inj (n := 0) (x := .reg l i r) eq).1
      have kl := (Input.reg.inj same).1
      subst l
      simp_all
    · have same := (perfect_inj eq).1
      unfold marker at same
      obtain ⟨rfl,rfl,_⟩ := Input.reg.inj same
      rw [view, if_pos rfl]
      exact .register ⟨rfl,rfl⟩
  | check l i c ok =>
    rw [view] at eq
    split at eq
    · exact (not_raw _ _ _ _ eq).elim
    · obtain ⟨same,rfl⟩ := perfect_inj (n := 0) (x := N.marker l i) eq
      unfold marker at same
      obtain ⟨rfl,rfl,_⟩ := Input.reg.inj same
      rw [view, if_pos rfl]
      exact .color ok
  | transfer e a ok b =>
    rw [view] at eq
    split at eq
    · split at eq
      · exact (not_map _ _ _ _ _ eq).elim
      · exact (not_raw _ _ _ _ eq).elim
    · exact (not_raw _ _ _ _ eq).elim

theorem shape (k : Id N) (p : Bool → Tree N.Input)
    (tested : ∀ j, observe (N.view (!k.side)) (p j) = perfect (N.marker k j) (N.depth k))
    (same : observe (N.view k.side) (p false) = observe (N.view k.side) (p true)) :
    Typed (N.color k) (N.depth k) (observe (N.view k.side) (p false)) := by
  apply twins (classify k false) (classify k true) _ _ _ _ (tested false) (tested true) same
  intro c h g
  cases c <;> simp_all [registers]

end Net
end JCA.Tiling
