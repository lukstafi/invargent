import «thesis-review-40»

namespace InvarGenT.GuardCut
open GroundedClients

/-- Bridge from `NumSort`'s `supplied` collection (`NumSort.ml:253-254`)
    to `GroundedClients.ranked_cut`. Each provider whose premise is strictly
    shorter and entailed by `D i` contributes its conclusion `C j`. -/
theorem ranked_cut_supplied {P : Prop} {I : Type} {D C H : I → Prop} (rank : I → Nat)
    (derive : ∀ i, P → D i → (∀ j, rank j < rank i → (D i → D j) → C j) → H i) :
    (P ∧ ∀ i, D i → C i) ↔ (P ∧ ∀ i, D i ∧ H i → C i) :=
  ranked_cut rank (fun i p di prev =>
    derive i p di (fun j lt imp => prev j lt (imp di)))

/-- Indexed unconditional cut: specialization of `ranked_cut` where every
    imported binding follows from `P` alone. -/
theorem guarded_cut_indexed {P : Prop} {I : Type} {D C H : I → Prop}
    (entailed : ∀ i, P → H i) :
    (P ∧ ∀ i, D i → C i) ↔ (P ∧ ∀ i, D i ∧ H i → C i) :=
  ranked_cut (fun _ => 0) (fun i p _ _ => entailed i p)

/-- Live-witness preservation for the supplied ranked cut. Among valuations
    compatible with a candidate answer `A` that satisfies the pass, a guard
    retains the exact same live witnesses after importing `H i`, so a live
    guard cannot be dropped as dead code (`NumAbdBranches.ml:326-338`). -/
theorem live_witnesses_supplied {X I : Type} {A P : X → Prop} {D C H : I → X → Prop}
    (rank : I → Nat)
    (derive : ∀ x i, P x → D i x →
      (∀ j, rank j < rank i → (D i x → D j x) → C j x) → H i x)
    (solves : ∀ x, A x → P x ∧ ∀ j, D j x → C j x) (i : I) :
    (∃ x, A x ∧ D i x) ↔ (∃ x, A x ∧ D i x ∧ H i x) :=
  same_live_witnesses (fun x ax dix =>
    let ⟨px, allC⟩ := solves x ax
    derive x i px dix (fun j _ imp => allC j (imp dix)))

/-- Disjunction survival under a common context `B`: a binding is entailed
    globally iff every disjunct entails it. -/
theorem disj_entails_iff {V : Type} {B A₁ A₂ H : V → Prop} :
    (∀ ρ, B ρ ∧ (A₁ ρ ∨ A₂ ρ) → H ρ) ↔
    (∀ ρ, B ρ ∧ A₁ ρ → H ρ) ∧ (∀ ρ, B ρ ∧ A₂ ρ → H ρ) := by
  constructor
  · intro h
    exact ⟨fun ρ ⟨b, a₁⟩ => h ρ ⟨b, Or.inl a₁⟩, fun ρ ⟨b, a₂⟩ => h ρ ⟨b, Or.inr a₂⟩⟩
  · rintro ⟨h₁, h₂⟩ ρ ⟨b, a₁ | a₂⟩
    · exact h₁ ρ ⟨b, a₁⟩
    · exact h₂ ρ ⟨b, a₂⟩

theorem disj_entails_inconsistent_right {V : Type} {B A₁ A₂ H : V → Prop}
    (dead : ∀ ρ, ¬ (B ρ ∧ A₂ ρ)) (live : ∀ ρ, B ρ ∧ A₁ ρ → H ρ) :
    ∀ ρ, B ρ ∧ (A₁ ρ ∨ A₂ ρ) → H ρ :=
  disj_entails_iff.mpr ⟨live, fun ρ h => False.elim (dead ρ h)⟩

theorem disj_entails_inconsistent_left {V : Type} {B A₁ A₂ H : V → Prop}
    (dead : ∀ ρ, ¬ (B ρ ∧ A₁ ρ)) (live : ∀ ρ, B ρ ∧ A₂ ρ → H ρ) :
    ∀ ρ, B ρ ∧ (A₁ ρ ∨ A₂ ρ) → H ρ :=
  disj_entails_iff.mpr ⟨fun ρ h => False.elim (dead ρ h), live⟩

theorem disj_entails_shared {V : Type} {B A₁ A₂ H : V → Prop}
    (h₁ : ∀ ρ, B ρ ∧ A₁ ρ → H ρ) (h₂ : ∀ ρ, B ρ ∧ A₂ ρ → H ρ) :
    ∀ ρ, B ρ ∧ (A₁ ρ ∨ A₂ ρ) → H ρ :=
  disj_entails_iff.mpr ⟨h₁, h₂⟩

/-- Branch-local cut: a binding entailed by one disjunct `P₁` alone enters
    the guard inside that disjunct without altering `P₂`. -/
theorem branch_local_cut {P₁ P₂ D C H : Prop} (ent : P₁ → H) :
    ((P₁ ∨ P₂) ∧ (D → C)) ↔ ((P₁ ∧ ((D ∧ H) → C)) ∨ (P₂ ∧ (D → C))) := by
  constructor
  · rintro ⟨p₁ | p₂, imp⟩
    · exact Or.inl ⟨p₁, fun ⟨d, _⟩ => imp d⟩
    · exact Or.inr ⟨p₂, imp⟩
  · rintro (⟨p₁, imp⟩ | ⟨p₂, imp⟩)
    · exact ⟨Or.inl p₁, fun d => imp ⟨d, ent p₁⟩⟩
    · exact ⟨Or.inr p₂, imp⟩

/-- An arbitrary alternating quantifier prefix over one shared variable universe. -/
inductive Prefix (V : Type) where
  | nil
  | all (v : V) (rest : Prefix V)
  | ex (v : V) (rest : Prefix V)

def update {V D : Type} [DecidableEq V] (ρ : V → D) (v : V) (d : D) : V → D :=
  fun w => if w = v then d else ρ w

def Prefix.eval {V D : Type} [DecidableEq V] :
    Prefix V → ((V → D) → Prop) → (V → D) → Prop
  | .nil, φ, ρ => φ ρ
  | .all v rest, φ, ρ => ∀ d, rest.eval φ (update ρ v d)
  | .ex v rest, φ, ρ => ∃ d, rest.eval φ (update ρ v d)

/-- Pointwise matrix equivalence lifts unchanged through any quantifier prefix. -/
theorem Prefix.equiv {V D : Type} [DecidableEq V] (Q : Prefix V) {φ ψ : (V → D) → Prop}
    (h : ∀ ρ, φ ρ ↔ ψ ρ) (ρ : V → D) :
    Q.eval φ ρ ↔ Q.eval ψ ρ := by
  induction Q generalizing ρ with
  | nil => exact h ρ
  | all v rest ih => exact forall_congr' (fun d => ih (update ρ v d))
  | ex v rest ih => exact exists_congr (fun d => ih (update ρ v d))

/-- One-arm negative control over `B = (0 ≤ i ≤ 1 ∧ 0 ≤ k ≤ 4)`.
    Arm 1 (`k ≤ 0`) forces `k = 0`, while arm 2 (`1 ≤ i`) permits `i = k = 1`.
    Importing `k = 0` globally into `D = (k ≤ 1) → C = (2*k ≤ 1)` makes the
    strengthened row hold (with live guard witness `(1, 0)`) while the
    original row fails at `(1, 1)`. -/
def ControlBox (i k : Int) : Prop :=
  0 ≤ i ∧ i ≤ 1 ∧ 0 ≤ k ∧ k ≤ 4

def OneArmPremise (i k : Int) : Prop :=
  ControlBox i k ∧ (k ≤ 0 ∨ 1 ≤ i)

theorem one_arm_cut_fails :
    (∀ i k, ControlBox i k ∧ k ≤ 0 → k = 0) ∧
    (∀ i k, OneArmPremise i k → (k ≤ 1 ∧ k = 0) → 2 * k ≤ 1) ∧
    (OneArmPremise 1 0 ∧ (0 : Int) ≤ 1 ∧ (0 : Int) = 0) ∧
    (OneArmPremise 1 1 ∧ (1 : Int) ≤ 1 ∧ ¬ (2 * (1 : Int) ≤ 1)) ∧
    ¬ (∀ i k, OneArmPremise i k → k ≤ 1 → 2 * k ≤ 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i k ⟨⟨_, _, hk, _⟩, hle⟩; omega
  · intro i k _ ⟨_, hk⟩; omega
  · unfold OneArmPremise ControlBox; omega
  · unfold OneArmPremise ControlBox; omega
  · intro h
    have bad := h 1 1 (by unfold OneArmPremise ControlBox; omega) (by decide)
    omega

/-- On the same one-arm premise, keeping `k = 0` local to the `k ≤ 0` branch
    preserves equivalence. -/
theorem one_arm_branch_local (i k : Int) :
    (OneArmPremise i k ∧ (k ≤ 1 → 2 * k ≤ 1)) ↔
    ((ControlBox i k ∧ k ≤ 0 ∧ (k ≤ 1 ∧ k = 0 → 2 * k ≤ 1)) ∨
     (ControlBox i k ∧ 1 ≤ i ∧ (k ≤ 1 → 2 * k ≤ 1))) := by
  have split : OneArmPremise i k ↔ (ControlBox i k ∧ k ≤ 0) ∨ (ControlBox i k ∧ 1 ≤ i) := by
    unfold OneArmPremise
    exact and_or_left
  rw [split]
  have h := branch_local_cut
    (P₁ := ControlBox i k ∧ k ≤ 0)
    (P₂ := ControlBox i k ∧ 1 ≤ i)
    (D := k ≤ 1) (C := 2 * k ≤ 1) (H := k = 0)
    (fun ⟨⟨_, _, hk, _⟩, hle⟩ => by omega)
  simpa only [and_assoc] using h

end InvarGenT.GuardCut
