import JCA.Restricted.Skolem

namespace JCA.Restricted
open Programs Pattern

variable {S X H : Type} {r : S → Nat} (P : Program r X)

namespace Plan
open Program
noncomputable section

variable (Q : X → P.Term H) (t : P.Term H) (a : Plan P H)

def source (i : Bool) : H ⊕ P.β i → P.Term (P.Id ⊕ H)
  | .inl h => hole (.inr h)
  | .inr y => hole (.inl (P.pos (.beta i y)))

def write : P.Var → P.Term (P.Id ⊕ H)
  | .arg => P.tag (fun x => (Q x).sub (fun h => hole (.inr h)))
  | .ret => t.sub (fun h => hole (.inr h))
  | .fit _ x => (Q x).sub (fun h => hole (.inr h))
  | .alpha i x => hole (.inl (P.pos (.alpha i x)))
  | .beta i y => hole (.inl (P.pos (.beta i y)))
  | .gamma i z => (a i z).sub (source P i)

def install := equations (List.ofFn (fun j : P.Id => j)) (fun j => write P Q t a (P.name j))

def play (θ : H → P.Ty) (u : P.Valuation) (j : P.Id) :=
  (write P Q t a (P.name j)).eval (Sum.elim u θ)

theorem legal (θ : H → P.Ty) : Legal P.univ (play P Q t a θ) := by
  constructor
  · intro u j hj
    rw [← P.pos_name j] at hj ⊢
    rw [P.univ_pos] at hj
    rw [play,P.name_pos]
    generalize P.name j = x at *
    cases x <;> first | rfl | exact False.elim hj
  · intro u v j hj same
    rw [← P.pos_name j] at hj same ⊢
    rw [P.univ_pos] at hj
    rw [play,play,P.name_pos]
    generalize P.name j = x at *
    cases x with
    | arg | ret | fit => simp [write,eval_sub,eval]
    | alpha | beta => exact (hj trivial).elim
    | gamma i z =>
      rw [write,eval_sub,eval_sub]
      apply congr_eval
      rintro (h|y) _
      · rfl
      · exact same (P.pos (.beta i y)) ((P.univ_pos _).mpr trivial)
          (P.before (Var.copy_earlier i _ _))

theorem fixed (θ : H → P.Ty) (u : P.Valuation) :
    play P Q t a θ (play P Q t a θ u) = play P Q t a θ u := by
  have same (j) (h : P.univ j) := (legal P Q t a θ).1 u j h
  funext j
  rw [← P.pos_name j,play,play,P.name_pos]
  cases P.name j with
  | arg | ret | fit => simp [write,eval_sub,eval]
  | alpha | beta => exact same _ ((P.univ_pos _).mpr trivial)
  | gamma i z =>
    rw [write,eval_sub,eval_sub]
    apply congr_eval
    rintro (h|y) _
    · rfl
    · exact same _ ((P.univ_pos _).mpr trivial)

theorem installed (v : P.Valuation) (θ : H → P.Ty) :
    Holds (install P Q t a) (Sum.elim v θ) ↔ v = play P Q t a θ v := by
  have cover : ∀ j : P.Id, j ∈ List.ofFn (fun i : P.Id => i) :=
    fun j => List.mem_ofFn.mpr ⟨j,rfl⟩
  rw [install,holds_equations cover,funext_iff]
  rfl

theorem valid : Valid P.univ (install P Q t a) :=
  fun θ => ⟨_,legal P Q t a θ,fun u => (installed P Q t a _ _).mpr (fixed _ _ _ _ _ u).symm⟩

theorem projects_iff (v : P.Valuation) :
    projects (install P Q t a) v ↔ ∃ θ u, v = play P Q t a θ u := by
  constructor
  · rintro ⟨θ,h⟩
    exact ⟨θ,v,(installed P Q t a v θ).mp h⟩
  · rintro ⟨θ,u,rfl⟩
    exact ⟨θ,(installed P Q t a _ _).mpr (fixed _ _ _ _ _ u).symm⟩

theorem pair_iff (s u : P.Ty) :
    P.Pair (install P Q t a) s u ↔
      ∃ θ, s = (P.tag Q).eval θ ∧ u = t.eval θ := by
  constructor
  · rintro ⟨v,h,rfl,rfl⟩
    obtain ⟨θ,w,rfl⟩ := (projects_iff P Q t a v).mp h
    exact ⟨θ,by simp [play,write,eval_sub,eval]⟩
  · rintro ⟨θ,rfl,rfl⟩
    refine ⟨_,(projects_iff P Q t a _).mpr ⟨θ,fun _ => P.R,rfl⟩,?_⟩
    simp [play,write,eval_sub,eval]

end
end Plan
end JCA.Restricted
