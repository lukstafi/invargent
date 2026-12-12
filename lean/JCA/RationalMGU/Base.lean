import JCA.Rational
import JCA.Answers

/- Finite systems of ordinary equations now interpreted over rational
   trees. A presentation lists one instruction per state. A state may
   copy a parameter, or build one constructor from successor states. -/
namespace JCA.Rational
variable {S X H I B Y : Type} {rank : S → Nat}

def eval (θ : X → Tree rank) : Pattern rank X → Tree rank
  | .hole x => θ x
  | .node g args => Tree.node g (fun i => eval θ (args i))

theorem eval_sub (p : Pattern rank X) (σ : X → Pattern rank Y) (θ : Y → Tree rank) :
    eval θ (p.sub σ) = eval (fun x => eval θ (σ x)) p := by
  induction p <;> simp_all [Pattern.sub,eval]

def Holds (E : Constraint rank X) (θ : X → Tree rank) :=
  ∀ e ∈ E, eval θ e.lhs = eval θ e.rhs

theorem holds_map (E : Constraint rank X) (σ : X → Pattern rank Y) (θ : Y → Tree rank) :
    Holds (E.map (Eqn.map σ)) θ ↔ Holds E (fun x => eval θ (σ x)) := by
  simp [Holds,Eqn.map,eval_sub]

def projects (E : Constraint rank (X ⊕ B)) (v : X → Tree rank) :=
  ∃ b, Holds E (Sum.elim v b)

theorem holds_equations {xs : List X} (cover : ∀ x, x ∈ xs)
    (t : X → Pattern rank (X ⊕ B)) (g : X → Tree rank) (b : B → Tree rank) :
    Holds (JCA.equations xs t) (Sum.elim g b) ↔ ∀ x, g x = eval (Sum.elim g b) (t x) := by
  simp [JCA.equations,Holds,eval,cover]

structure Presentation (rank : S → Nat) (X H I : Type) where
  nodes : I → H ⊕ (Σ f : S, Fin (rank f) → I)
  root : X → I
  states : List I
  cover : ∀ i, i ∈ states

def Step (P : Presentation rank X H I) (ρ : H → Tree rank) (z : I → Tree rank) :=
  ∀ i, z i = match P.nodes i with
  | .inl h => ρ h
  | .inr ⟨f,args⟩ => Tree.node f (fun j => z (args j))

def Inst (P : Presentation rank X H I) (v : X → Tree rank) :=
  ∃ ρ z, Step P ρ z ∧ ∀ x, v x = z (P.root x)

theorem step_unique {P : Presentation rank X H I} {ρ : H → Tree rank} {z z' : I → Tree rank}
    (a : Step P ρ z) (b : Step P ρ z') : z = z' := by
  funext i
  apply Tree.ext
  intro p
  induction p generalizing i with
  | nil =>
    rw [a i,b i]
    cases P.nodes i with
    | inl => rfl
    | inr y => cases y; rfl
  | cons j p ih =>
    rw [a i,b i]
    cases P.nodes i with
    | inl => rfl
    | inr y =>
      obtain ⟨f,args⟩ := y
      simp only [Tree.node,layer]
      split
      · exact ih _
      · rfl

end JCA.Rational
