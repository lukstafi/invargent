import JCA.Restricted.Check
import JCA.Maximal.Join

namespace JCA.Restricted
open Programs Pattern Maximal

variable {S X Y H : Type} {r : S → Nat}

/-- Two successful openings separate any syntactically distinct pair
    of public indices. -/
def Focused (P : Program r X) (Q : X → P.Term H) :=
  ∃ a b, inst Q a ∧ inst (intro P false) a ∧ inst Q b ∧ inst (intro P true) b ∧
    ∀ x y, a x = a y → b x = b y → Q x = Q y

theorem focus [DecidableEq S] (P : Program r X) {Q : X → P.Term H} (h : Accept P Q) :
    ∃ (Y : Type) (R : X → P.Term Y), Accept P R ∧ Focused P R := by
  obtain ⟨a,⟨θ,f⟩,pre⟩ := (h false).1
  obtain ⟨b,⟨ρ,g⟩,post⟩ := (h true).1
  let R : X → P.Term (Disagreement P.rank Empty Empty) := fun x => lgg (lift (a x)) (lift (b x))
  have one : inst R a := by
    refine ⟨fun p => p.1.eval Empty.elim,fun x => ?_⟩
    rw [← eval_sub (R x) Prod.fst]
    simp only [R,(lgg_spec _ _).1,eval_lift]
  have two : inst R b := by
    refine ⟨fun p => p.2.eval Empty.elim,fun x => ?_⟩
    rw [← eval_sub (R x) Prod.snd]
    simp only [R,(lgg_spec _ _).2,eval_lift]
  refine ⟨_,R,?_,a,b,one,pre,two,post,fun x y e k => by simp only [R,e,k]⟩
  intro i
  constructor
  · cases i
    · exact ⟨a,one,pre⟩
    · exact ⟨b,two,post⟩
  · rintro v ⟨μ,m⟩
    apply (h i).2 v
    have sub (p : P.Term H) (η : H → P.Ty) :
        p.sub (fun z => lift (η z)) = (lift (p.eval η) : P.Term Empty) := by
      induction p <;> simp_all [Pattern.sub,eval,lift]
    refine ⟨fun x => (lgg (lift (θ x)) (lift (ρ x))).eval μ,fun x => ?_⟩
    rw [m]
    simp only [R,f,g,← sub,lgg_sub,eval_sub]

end JCA.Restricted
