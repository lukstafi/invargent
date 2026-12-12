import JCA.Programs.Extract

namespace JCA.Programs.Compiles
open Pattern Program

variable {S X B H : Type} {r : S → Nat} {P : Program r X} {D C : Bool → Constraint r X}
    (A : Compiles P D C)

include A

/-- The raw solution has to type every arm that can open at the
    *same* argument and result types, even if its original witness
    opened neither. -/
theorem on_case {F : Constraint P.rank (P.Id ⊕ B)} (ok : P.Solution F)
    {g : P.Indices} {t : P.Ty} (pair : P.Pair F (P.T g) t)
    (i : Bool) (guard : Holds (P.embed D i) g) :
    Holds (P.embed C i) g ∧ t = P.R := by
  obtain ⟨b,eq⟩ := (A.guard _ _).mp guard
  let u := P.tape i g b
  obtain ⟨v,h,arg,ret,openAll⟩ := arbitrary_opening ok pair u
  have alpha (x) : v (P.pos (.alpha i x)) = g x :=
    (openAll _ ((P.univ_pos (.alpha i x)).mpr trivial)).trans (P.tape_alpha i g b x)
  have beta (y) : v (P.pos (.beta i y)) = b y :=
    (openAll _ ((P.univ_pos (.beta i y)).mpr trivial)).trans (P.tape_beta i g b y)
  have can : P.Opens i v := by
    rw [Opens,funext alpha,funext beta,eq]
    exact ⟨arg.symm,rfl⟩
  have case := ((P.solution_iff _).mp ok).2 (.body i)
  have applies := (P.applies_iff i v).mp (case.2 v h ((P.opens_iff i v).mpr can))
  refine ⟨?_,ret.symm.trans applies.2⟩
  rw [← eq]
  exact (A.use _ _).mpr ⟨_,applies.1.trans (funext beta)⟩

theorem answer {F : Constraint P.rank (P.Id ⊕ B)} (ok : P.Solution F)
    {Q : P.Id → P.Term H} (pres : Presents F Q) :
    Answers (P.embed D) (P.embed C) (inst (P.extract Q)) := by
  intro i
  constructor
  · obtain ⟨v,h,⟨matched,indices⟩,_⟩ := P.live ok i
    obtain ⟨g,q,e⟩ := argument ok pres h
    have eq := (P.T_inj).mp (matched.trans e)
    exact ⟨g,q,(A.guard _ _).mpr ⟨_,indices.symm.trans eq⟩⟩
  · intro g q guard
    obtain ⟨_,pair⟩ := (range ok pres _).mpr ⟨_,q,rfl⟩
    exact (A.on_case ok pair i guard).1

/-- The reverse half of FSCD prop:translation preserves the *whole*
    argument relation of the written solution, including instances at
    which no case applies. -/
theorem exact_argument {F : Constraint P.rank (P.Id ⊕ B)} (ok : P.Solution F) :
    ∃ Q : X → P.Term (P.Id ⊕ B), Answers (P.embed D) (P.embed C) (inst Q) ∧
      ∀ t, P.Arg F t ↔ ∃ g, inst Q g ∧ t = P.T g := by
  obtain ⟨Q,pres,_⟩ := realize ok
  exact ⟨_,A.answer ok pres,range ok pres⟩

/-- FSCD prop:translation, for the four actual constraints and the
    normalized quantifier prefix of the two-case match. -/
theorem translation : P.Typable ↔ HasAnswer (P.embed D) (P.embed C) := by
  rw [answers_are_patterns false P.xs.complete]
  constructor
  · rintro ⟨_,F,h⟩
    obtain ⟨Q,a,_⟩ := A.exact_argument h
    exact ⟨_,Q,a⟩
  · rintro ⟨_,Q,a⟩
    exact ⟨_,_,A.accepted Q a⟩

theorem raw_equations :
    HasPrefixAnswer P.univ P.premise P.conclusion ↔ HasAnswer (P.embed D) (P.embed C) :=
  P.typable_iff.symm.trans A.translation

end JCA.Programs.Compiles

namespace JCA.Programs
variable {S X : Type} {r : S → Nat} {D C : Bool → Constraint r X}

/-- All the declarations are obtained by unifying over the old
    signature. Answers may use the new type constructors and arrow. -/
theorem translation (xs : Roster X) (h : Feasible D C) :
    let P := (prepare xs h).program
    P.Typable ↔ HasAnswer (P.embed D) (P.embed C) := (prepare xs h).compiles.translation

end JCA.Programs
