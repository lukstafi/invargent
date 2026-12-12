import JCA.Restricted.Semantics

namespace JCA.Restricted
open Programs Pattern

variable {S X H B : Type} {r : S → Nat}

scoped instance [DecidableEq S] : DecidableEq (Symbol S) := by
  intro s t
  rcases s with x | _ | i | _ | _ <;> rcases t with y | _ | j | _ | _ <;>
    first
    | exact isTrue rfl
    | exact if h : x = y then isTrue (h ▸ rfl) else isFalse fun e => h (Symbol.original.inj e)
    | exact if h : i = j then isTrue (h ▸ rfl) else isFalse fun e => h (Symbol.field.inj e)
    | exact isFalse (by intro h; cases h)

def tuple (xs : Roster X) (Q : X → Pattern r H) (i : xs.Id) := Q (xs.items.get i)

theorem covers [DecidableEq S] [DecidableEq B] [DecidableEq H] (a : Alphabet r)
    (xs : Roster X) (Q : X → Pattern r H) (U : X → Pattern r B) :
    Maximal.covers a.base (tuple xs U) (tuple xs Q) = true ↔
      ∀ g, inst Q g → inst U g := by
  rw [Maximal.covers_iff a,Maximal.match_iff a]
  constructor
  · rintro ⟨σ,h⟩ g ⟨θ,e⟩
    refine ⟨fun b => (σ b).eval θ,?_⟩
    intro x
    have eq := h (xs.key x)
    simp only [tuple,Roster.at_key] at eq
    rw [← eval_sub,eq,e]
  · intro h
    refine (Maximal.match_iff a _ _).mp ?_
    rintro g ⟨θ,e⟩
    obtain ⟨ρ,f⟩ := h _ ⟨θ,fun _ => rfl⟩
    exact ⟨ρ,fun i => (e i).trans (f _)⟩

variable (P : Program r X) (Q : X → P.Term H) (i : Bool)

def joint : Constraint P.rank (H ⊕ P.β i) :=
  P.xs.items.map fun x =>
    ⟨(Q x).sub (fun h => hole (.inl h)),(intro P i x).sub (fun y => hole (.inr y))⟩

theorem joint_iff (θ : H ⊕ P.β i → P.Ty) :
    Holds (joint P Q i) θ ↔
      (fun x => (Q x).eval (fun h => θ (.inl h))) = P.introIndices i (fun y => θ (.inr y)) := by
  simp [joint,Holds,eval_sub,eval,P.xs.complete,funext_iff,Program.introIndices,intro]

variable [DecidableEq S] [DecidableEq H] [DecidableEq (P.β i)] [DecidableEq (P.γ i)]

/-- Unify the proposed domain with the constructor. The consumer
    tuple must cover the resulting tuple of field arguments. -/
def checkRow : Bool :=
  match Decision.unify (joint P Q i) with
  | none => false
  | some μ => Maximal.covers P.R (tuple (P.beta i) (use P i))
      (tuple (P.beta i) (fun y => μ (.inr y)))

theorem checkRow_iff : checkRow P Q i = true ↔ Row P Q i := by
  rw [checkRow]
  cases e : Decision.unify (joint P Q i) with
  | none =>
    refine ⟨fun h => by contradiction,?_⟩
    rintro ⟨⟨g,⟨θ,h⟩,b,f⟩,_⟩
    have good := (Decision.unify_iff P.R _).mpr
      ⟨Sum.elim θ b,(joint_iff P Q i _).mpr ((funext h).symm.trans (funext f))⟩
    rw [e] at good
    contradiction
  | some μ =>
    have m := Decision.unify_mgu e
    change Maximal.covers P.alphabet.base _ _ = _ ↔ _
    rw [covers]
    constructor
    · intro h
      constructor
      · let θ := fun _ : H ⊕ P.β i => P.R
        have eq := (joint_iff P Q i _).mp (m.unifies.instances θ)
        exact ⟨_,⟨_,fun _ => rfl⟩,⟨_,congrFun eq⟩⟩
      · rintro g ⟨θ,f⟩ b eq
        have holds := (joint_iff P Q i (Sum.elim θ b)).mpr ((funext f).symm.trans eq)
        obtain ⟨ρ,k⟩ := (m.instances _).mp holds
        exact h b ⟨ρ,fun y => k (.inr y)⟩
    · rintro ok b ⟨θ,f⟩
      have eq := (joint_iff P Q i _).mp (m.unifies.instances θ)
      rw [funext f]
      exact ok.2 _ ⟨_,fun _ => rfl⟩ _ eq

end JCA.Restricted
