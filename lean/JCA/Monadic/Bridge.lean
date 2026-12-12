import JCA.Monadic.Encode

namespace JCA.Monadic
open Words
variable {S X H I : Type} {rank : S → Nat}
    (U : X → Prop) [DecidablePred U] (tips : X → Leaf (Const rank) H)
    (σ : X → List (Letter rank)) (mono : Mono rank)

def instanceAt (θ : H → Value rank) (i : X) :=
  (tuple U tips σ i).eval (ground ∘ θ)

include mono in
theorem instance_iff (g) :
    inst (tuple U tips σ) g ↔ ∃ θ, g = instanceAt U tips σ θ := by
  constructor
  · rintro ⟨ρ,all⟩
    have obtainTree (x) := onto mono (ρ x)
    refine ⟨fun x => (obtainTree x).choose,?_⟩
    have eq : ρ = ground ∘ (fun x => (obtainTree x).choose) :=
      funext fun x => (obtainTree x).choose_spec.symm
    rw [eq] at all
    exact funext all
  · rintro ⟨θ,rfl⟩
    exact ⟨ground ∘ θ,fun _ => rfl⟩

theorem holds_iff (es : Constraint rank X) (θ : H → Value rank) (τ) :
    holds (realize σ τ (rows U tips mono es)) θ ↔ Holds es (instanceAt U tips σ θ) := by
  simp only [holds,realize,rows,List.forall_mem_map,Holds,instanceAt]
  exact forall_congr' fun e => forall_congr' fun _ => by
    rw [← injective,side_value,side_value]
    rfl

theorem answers_iff (D C : I → Constraint rank X) (τ) :
    Answers D C (inst (tuple U tips σ)) ↔
      ∀ i, Valid (realize σ τ (rows U tips mono (D i)))
        (realize σ τ (rows U tips mono (C i))) := by
  simp only [Answers,Valid,holds_iff,instance_iff U tips σ mono]
  apply forall_congr'
  intro i
  constructor
  · rintro ⟨⟨_,⟨θ,rfl⟩,h⟩,all⟩
    exact ⟨⟨θ,h⟩,fun ρ => all _ ⟨ρ,rfl⟩⟩
  · rintro ⟨⟨θ,h⟩,all⟩
    refine ⟨⟨_,⟨θ,rfl⟩,h⟩,?_⟩
    rintro _ ⟨ρ,rfl⟩
    exact all ρ

include mono in
theorem two (A : Alphabet rank) : ∃ u v : Value rank, u ≠ v := by
  obtain ⟨f,args⟩ := A.base
  obtain ⟨other,away⟩ := A.avoid f
  obtain ⟨u,h⟩ := onto mono other
  obtain ⟨v,g⟩ := onto mono (.node f args)
  exact ⟨u,v,fun eq => away args (h.symm.trans ((congrArg ground eq).trans g))⟩

variable [DecidableEq S] [DecidableEq H] (is : List I) (D C : I → Constraint rank X)

def compile : Menu (Letter rank) (Variables X I) :=
  joint is (fun i => emit (D i).length 0 (rows U tips mono (D i)) (rows U tips mono (C i)))

theorem compile_iff (A : Alphabet rank) (cover : ∀ i, i ∈ is) :
    (∃ ρ, Accepts ρ (compile U tips mono is D C)) ↔
      ∃ σ, Answers D C (inst (tuple U tips σ)) := by
  obtain ⟨u,v,diff⟩ := two mono A
  rw [compile,joint_iff cover]
  apply exists_congr
  intro μ
  rw [answers_iff U tips μ mono D C (fun _ => [])]
  apply forall_congr'
  intro i
  exact correct u v diff (closed U tips mono _) (closed U tips mono _) (by simp [rows]) _ _

end JCA.Monadic
