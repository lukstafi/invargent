import JCA.RationalReplay.Guarded

namespace JCA.RationalReplay
variable {S Q X H I : Type} {rank : S → Nat}
  (P : Rational.Presentation rank (Q ⊕ X) H I)

def read (z : I → Rational.Tree rank) (x : X) := z (P.root (.inr x))

/-- A parameter reads one of the pins, which can in turn refer to the
    output coordinates of the graph. Every graph state remains guarded. -/
def feedback (F : H → Pin rank X) (i : I) : Pin rank I :=
  match P.nodes i with
  | .inl h => (F h).sub (fun x => .hole (P.root (.inr x)))
  | .inr ⟨f,args⟩ => ⟨f,fun j => .hole (args j)⟩

theorem feedback_iff (F : H → Pin rank X) (z : I → Rational.Tree rank) :
    Rational.Step P (ports F (read P z)) z ↔ ∀ i, z i = (feedback P F i).val z := by
  unfold Rational.Step feedback
  apply forall_congr'
  intro i
  cases P.nodes i with
  | inl h =>
    simp only [Pin.val_sub]
    rfl
  | inr d => cases d; rfl

theorem feedback_exists (F : H → Pin rank X) :
    ∃ z, Rational.Step P (ports F (read P z)) z := by
  obtain ⟨z,h⟩ := guarded_exists P.states P.cover (feedback P F)
  exact ⟨z,(feedback_iff P F z).mpr h⟩

theorem feedback_unique (F : H → Pin rank X) {z z' : I → Rational.Tree rank}
    (step : Rational.Step P (ports F (read P z)) z)
    (step' : Rational.Step P (ports F (read P z')) z') : z = z' :=
  guarded_unique (feedback P F) ((feedback_iff P F z).mp step)
    ((feedback_iff P F z').mp step')

variable {P} {qs : List Q} {p : Q → Pin rank X} {C : Constraint rank (Q ⊕ X)}

theorem activated (allQ : ∀ q, q ∈ qs)
    (ok : Satisfies (premise qs p) C (Rational.Inst P)) :
    ∃ ρ z, Rational.Step P ρ z ∧
      ∀ q, z (P.root (.inl q)) = ports p (read P z) q := by
  obtain ⟨v,⟨ρ,z,h,e⟩,prem⟩ := ok.1
  rw [funext e] at prem
  exact ⟨ρ,z,h,congrFun (pinned allQ prem)⟩

theorem replay (allQ : ∀ q, q ∈ qs)
    (ok : Satisfies (premise qs p) C (Rational.Inst P))
    (F : H → Pin rank X)
    (linked : ∀ q, ∃ h, P.nodes (P.root (.inl q)) = .inl h ∧ F h = p q) :
    ∃ z, Rational.Step P (ports F (read P z)) z ∧ Row p C (read P z) := by
  obtain ⟨z,h⟩ := feedback_exists P F
  refine ⟨z,h,ok.2 (Sum.elim (ports p (read P z)) (read P z)) ⟨_,z,h,?_⟩
    ((holds_premise allQ p _ _).mpr rfl)⟩
  rintro (q | x)
  · obtain ⟨u,hu,he⟩ := linked q
    rw [h,hu]
    simp only [ports,Sum.elim_inl,he]
  · rfl

end JCA.RationalReplay
