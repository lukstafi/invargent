import JCA.Tiling.Reduction

namespace JCA.Tiling
open TwoObservations TwoObservations.Tree

variable {S T E C A B X : Type}

def shared : Nat → Ground
  | 0 => .atom
  | n+1 => .fork (shared n) (shared n)

theorem shared_perfect (f : X → Ground) (x : X) (r : Nat)
    (base : f x = shared r) (d : Nat) :
    observe f (perfect x d) = shared (r+d) := by
  induction d with
  | zero => exact base
  | succ d ih => simp [perfect, observe, ih, Nat.add_succ, shared]

namespace Net
variable (N : Net S T E C A B)

/-- A single ground chain witnesses compatibility. An expansion raises
    the rank of a pair above the ranks of its two component letters. -/
structure Ranks where
  src : S → Nat
  tgt : C → Nat
  imageRank : ∀ e a, N.allowed (N.source e) a →
    src (N.source e) = tgt (N.alphabet (N.target e)) +
      match N.image e a with
      | .one _ => 0
      | .pair _ _ => 1

variable {N}
namespace Ranks
variable (R : N.Ranks)

def rank : Id N → Nat
  | .source s => R.src s
  | .target t => R.tgt (N.alphabet t)
  | .privateCopy e => R.src (N.source e)

def level : Ink N → Nat
  | .source s _ => R.src s
  | .target c _ => R.tgt c
  | .privateCopy e _ => R.src (N.source e)

theorem allowed {k : Id N} {c : Ink N} (ok : N.permits k c) : R.level c = R.rank k := by
  cases k <;> cases c <;> simp only [permits] at ok <;> try contradiction
  · exact congrArg R.src ok.1.symm
  · exact congrArg R.tgt ok.symm
  · exact congrArg (fun e => R.src (N.source e)) ok.1.symm

def input : N.Input → Ground
  | .raw c => shared (R.level c)
  | .reg k _ n => shared (R.rank k + n.val)
  | .check k _ _ _ => shared (R.rank k)
  | .transfer e _ _ _ => shared (R.src (N.source e))

theorem mapped (e : E) (a : A) (ok : N.allowed (N.source e) a) :
    observe R.input (N.mapped e a) = shared (R.src (N.source e)) := by
  rw [R.imageRank e a ok]
  unfold Net.mapped
  cases N.image e a <;> rfl

theorem compatible (row : Bool) : N.Premise row R.input := by
  rw [premise_iff]
  intro h
  cases h with
  | raw => rfl
  | reg k i n =>
    rw [view]
    split
    · rfl
    · exact (shared_perfect R.input (N.marker k i) (R.rank k) rfl n.val).symm
  | check k j c ok =>
    rw [view]
    split
    · simp [observe,input,R.allowed ok]
    · rfl
  | transfer e a ok b =>
    cases row <;> cases b <;> try rfl
    exact (R.mapped e a ok).symm

end Ranks

/-- A pattern over arbitrary parameters. The prefix ∀H ∃Y requires
    every ground input tuple to extend to an instance of this pattern. -/
structure Tuple (N : Net S T E C A B) (X : Type) where
  inputs : N.Input → Tree X
  outputs : N.Output X

namespace Tuple

variable (P : N.Tuple X) (F : N.Facts)

def atInputs (f : X → Ground) (h : N.Input) := observe f (P.inputs h)

def Total := ∀ v : N.Input → Ground, ∃ f, P.atInputs f = v

def Sound := ∀ row (f : X → Ground), N.Premise row (P.atInputs f) →
    N.Conclusion F row (P.atInputs f) (P.outputs.sub f)

def Answer := P.Total ∧ P.Sound F ∧ ∀ row, ∃ f, N.Premise row (P.atInputs f)

def Common := P.Total ∧ P.Sound F ∧ ∃ f, ∀ row, N.Premise row (P.atInputs f)

theorem common_iff (R : N.Ranks) : P.Common F ↔ P.Answer F := by
  constructor
  · rintro ⟨t,h,f,ok⟩
    exact ⟨t,h,fun row => ⟨f,ok row⟩⟩
  · rintro ⟨t,h,_⟩
    obtain ⟨f,eq⟩ := t R.input
    exact ⟨t,h,f,fun row => eq.symm ▸ R.compatible row⟩

theorem bare (t : P.Total) (h : N.Input) : ∃ x, P.inputs h = .label x := by
  cases eq : P.inputs h with
  | atom =>
    obtain ⟨f,e⟩ := t fun _ => .fork .atom .atom
    have bad := congrFun e h
    simp [atInputs,eq,observe] at bad
  | fork =>
    obtain ⟨f,e⟩ := t fun _ => .atom
    have bad := congrFun e h
    simp [atInputs,eq,observe] at bad
  | label x => exact ⟨x,rfl⟩

theorem unique (t : P.Total) {h g : N.Input} (eq : P.inputs h = P.inputs g) : h = g := by
  classical
  apply Classical.byContradiction
  intro ne
  obtain ⟨f,e⟩ := t fun k => if k = g then .atom else .fork .atom .atom
  have bad := congrFun e h
  have good := congrFun e g
  simp only [atInputs,eq,ne,if_false,if_true] at bad good
  rw [good] at bad
  cases bad

noncomputable def freeze (x : X) : Tree N.Input := by
  classical
  exact if h : ∃ i, P.inputs i = .label x then .label h.choose else .atom

theorem inputs_freeze (t : P.Total) (v : N.Input → Ground) :
    P.atInputs (fun x => observe v (P.freeze x)) = v := by
  classical
  funext i
  obtain ⟨x,eq⟩ := P.bare t i
  have h : ∃ k, P.inputs k = .label x := ⟨i,eq⟩
  have same := P.unique t (h.choose_spec.trans eq.symm)
  simp only [atInputs,eq,observe,freeze,dif_pos h,same]

theorem strategy (ok : P.Answer F) : N.Relevant F (P.outputs.sub P.freeze) := by
  intro row v p
  have h := ok.2.1 row (fun x => observe v (P.freeze x))
  rw [P.inputs_freeze ok.1] at h
  rw [Output.comp]
  exact h p

end Tuple

/-- Equivalence for both consistency conventions. The common input
    assignment depends only on ranks, independently of the stored arrays. -/
theorem compatible_iff (F : N.Facts) (R : N.Ranks) :
    (∃ (X : Type) (P : N.Tuple X), P.Answer F) ↔ Nonempty (N.Arrays F) := by
  rw [← reduction]
  constructor
  · rintro ⟨_,P,ok⟩
    exact ⟨_,P.strategy F ok⟩
  · rintro ⟨o,ok⟩
    exact ⟨N.Input,⟨label,o⟩,fun v => ⟨v,rfl⟩,ok,fun row => ⟨R.input,R.compatible row⟩⟩

theorem common_iff (F : N.Facts) (R : N.Ranks) :
    (∃ (X : Type) (P : N.Tuple X), P.Common F) ↔ Nonempty (N.Arrays F) := by
  simp only [Tuple.common_iff _ _ R]
  exact compatible_iff F R

end Net
end JCA.Tiling
