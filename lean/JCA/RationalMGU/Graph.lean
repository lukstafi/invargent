import JCA.RationalMGU.Closure
import JCA.RationalMGU.Step

namespace JCA.Rational.Closure
variable {S V X : Type} {rank : S → Nat} (E : Constraint rank V) (xs : List V)

abbrev Shape := Σ f : S, Fin (rank f) → Class E xs

def shape {f : S} {a : Fin (rank f) → Pattern rank V}
    (ha : .node f a ∈ written E xs) : Shape E xs :=
  ⟨f,fun i => key E xs (a i) (child E xs ha i)⟩

def Describes (q : Class E xs) (s : Shape E xs) :=
  ∃ (f : S) (a : Fin (rank f) → Pattern rank V) (ha : .node f a ∈ written E xs),
    key E xs (.node f a) ha = q ∧ shape E xs ha = s

theorem unique (ok : Compatible E xs) {q : Class E xs} {s t : Shape E xs}
    (a : Describes E xs q s) (b : Describes E xs q t) : s = t := by
  obtain ⟨f,a,ha,h₁,rfl⟩ := a
  obtain ⟨g,b,hb,h₂,rfl⟩ := b
  have eq : Same E xs ⟨.node f a,ha⟩ ⟨.node g b,hb⟩ :=
    Quotient.exact (h₁.trans h₂.symm)
  cases ok eq
  have children : (fun i => key E xs (a i) (child E xs ha i)) =
      fun i => key E xs (b i) (child E xs hb i) :=
    funext fun i => Quotient.sound (eq.decompose i)
  rw [shape,shape,children]

/-- A variable-only class is a parameter. All other classes have a
    unique outgoing instruction as soon as labels are compatible. -/
noncomputable def instruction (q : Class E xs) : Class E xs ⊕ Shape E xs := by
  classical
  exact if h : ∃ s, Describes E xs q s then .inr h.choose else .inl q

theorem at_node (ok : Compatible E xs) {f : S} {a : Fin (rank f) → Pattern rank V}
    (ha : .node f a ∈ written E xs) :
    instruction E xs (key E xs (.node f a) ha) = .inr (shape E xs ha) := by
  have h : Describes E xs (key E xs _ ha) (shape E xs ha) := ⟨f,a,ha,rfl,rfl⟩
  rw [instruction,dif_pos (show ∃ s, Describes E xs (key E xs _ ha) s from ⟨_,h⟩)]
  exact congrArg Sum.inr (unique E xs ok (Exists.choose_spec _) h)

variable (pick : X → V) (mem : ∀ x, pick x ∈ xs)

noncomputable def graph : Presentation rank X (Class E xs) (Class E xs) where
  nodes := instruction E xs
  root x := key E xs (.hole (pick x)) (variable_mem E xs (mem x))
  states := classes E xs
  cover := cover E xs

/-- Any solution labels the classes consistently. At a free class
    the parameter is exactly this label. -/
theorem from_solution {θ : V → Tree rank} (h : Holds E θ) :
    Step (graph E xs pick mem) (value h) (value h) := by
  intro q
  simp only [graph,instruction]
  by_cases yes : ∃ s, Describes E xs q s
  · rw [dif_pos yes]
    obtain ⟨f,a,ha,root,form⟩ := yes.choose_spec
    rw [← form]
    exact congrArg (value h) root.symm
  · rw [dif_neg yes]

theorem labels {ρ z : Class E xs → Tree rank} (ok : Compatible E xs)
    (run : Step (graph E xs pick mem) ρ z) {f : S} {a : Fin (rank f) → Pattern rank V}
    (ha : .node f a ∈ written E xs) :
    z (key E xs (.node f a) ha) =
      Tree.node f (fun i => z (key E xs (a i) (child E xs ha i))) := by
  rw [run]
  simp only [graph,at_node E xs ok ha,shape]

end JCA.Rational.Closure
