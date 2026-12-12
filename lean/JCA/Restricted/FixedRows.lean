import JCA.Restricted.Box

namespace JCA.Restricted.Spare
open Binary Binary.Problem Binary.Signature Pattern Branching Programs

variable {G I H S X : Type} {L : Layout (G ⊕ I)} {R : Problem L H} {r : S → Nat}
  [DecidableEq I] (P : Padding r) (E : (add R).Index) (l : I → Source L H)

def goals (l : I → Source L H) (i : I) := raiseTerm (l i)

abbrev D := P.rows (Fixed.D E (goals l))
abbrev C := P.rows (Fixed.C E (goals l))

theorem recheck_fixed (binary : r P.f = 2) {Q : (add R).Var → Pattern r X}
    (ok : ∀ i, ∃ θ, Holds (D P E l i) (fun v => (Q v).eval θ))
    (θ : X → Tree r) (i : Bool) :
    ∃ ρ, Holds (D P E l i) (fun v => (Q v).eval ρ) ∧
      (Q (atSpare R)).eval ρ = (Q (atSpare R)).eval θ := by
  simp only [D,Padding.rows,Fixed.D,Fixed.holds_relabel] at *
  have sat : P.Compatible (Fixed.index E (goals l))
      (fun x => Q (Fixed.toOld (goals l) x)) := ok
  obtain ⟨ρ,h,same⟩ := recheck binary sat θ i
  exact ⟨ρ,h,same none⟩

theorem set_fixed (binary : r P.f = 2) (t : Tree r) (base : Ground L)
    (yes : ∃ d, (Fixed.change R l).Solves d) :
    ∃ (X : Type) (Q : (add R).Var → Pattern r X),
      Answers (D P E l) (C P E l) (inst Q) ∧ Q (atSpare R) = lift t := by
  obtain ⟨d,sol⟩ := (solvable _ base).mpr yes
  obtain ⟨X,Q,answer,fixed⟩ := setData P (R := Fixed.change R l) (Fixed.index E (goals l))
    binary t sol
  let Q' : (add R).Var → Pattern r X := fun v => Q (Fixed.toNew (goals l) v)
  have same (θ : X → Tree r) :
      (fun v => (Q' (Fixed.toOld (goals l) v)).eval θ) = (fun v => (Q v).eval θ) := by
    simp only [Q',Fixed.label_left]
    rfl
  refine ⟨_,Q',?_,fixed⟩
  simp only [D,C,Padding.rows,Fixed.D,Fixed.C,Answers,Fixed.holds_relabel]
  intro i
  constructor
  · obtain ⟨g,⟨θ,h⟩,pre⟩ := (answer i).1
    refine ⟨_,⟨θ,fun _ => rfl⟩,?_⟩
    rwa [same,← funext h]
  · rintro g ⟨θ,h⟩ pre
    rw [funext h,same] at pre ⊢
    exact (answer i).2 _ ⟨θ,fun _ => rfl⟩ pre

theorem get_fixed (binary : r P.f = 2) (base : Ground L) {Q : (add R).Var → Pattern r X}
    (ok : Answers (D P E l) (C P E l) (inst Q)) : ∃ d, (Fixed.change R l).Solves d := by
  apply (solvable _ base).mp
  apply (Fixed.reduction E (goals l) base).mp
  apply (P.extension binary _ _).mp
  exact (answers_are_patterns false E.variables.complete _ _).mpr ⟨_,_,ok⟩

end JCA.Restricted.Spare
