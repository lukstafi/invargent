import JCA.Programs.Match

namespace JCA.Programs.Compiles
open Pattern Program

variable {S X H : Type} {r : S → Nat} {P : Program r X} {D C : Bool → Constraint r X}
    (A : Compiles P D C) (Q : X → P.Term H) (t : P.Term H)

noncomputable section

/-- For every index pattern Q, expose Q in both fit tuples, use T(Q)
    as the argument type, and copy each consumer parameter from w. -/
def rhs : P.Var → P.Term (P.Id ⊕ H)
  | .arg => P.tag (fun x => (Q x).sub (fun y => hole (.inr y)))
  | .ret => t.sub (fun y => hole (.inr y))
  | .fit _ x => (Q x).sub (fun y => hole (.inr y))
  | .alpha i x => hole (.inl (P.pos (.alpha i x)))
  | .beta i y => hole (.inl (P.pos (.beta i y)))
  | .gamma i z => hole (.inl (P.pos (.beta i (A.copy i z))))

def install := equations (List.ofFn (fun j : P.Id => j)) (fun j => A.rhs Q t (P.name j))

/-- Play the two universal blocks verbatim. The only later moves are
    consumer instantiations, which read their own clause's earlier β. -/
def action (g : P.Indices) (out : P.Ty) (u : P.Valuation) : P.Var → P.Ty
  | .arg => P.T g
  | .ret => out
  | .fit _ x => g x
  | .alpha i x => u (P.pos (.alpha i x))
  | .beta i y => u (P.pos (.beta i y))
  | .gamma i z => u (P.pos (.beta i (A.copy i z)))

def play (g : P.Indices) (out : P.Ty) (u : P.Valuation) (j : P.Id) := A.action g out u (P.name j)

@[simp] theorem play_pos (g : P.Indices) (out : P.Ty) (u : P.Valuation) (x : P.Var) :
    A.play g out u (P.pos x) = A.action g out u x := by simp [play]

theorem play_legal (g : P.Indices) (out : P.Ty) : Legal P.univ (A.play g out) := by
  constructor
  · intro u j hj
    rw [← P.pos_name j] at hj ⊢
    rw [P.univ_pos] at hj
    rw [A.play_pos]
    generalize P.name j = x at *
    cases x <;> first | rfl | exact False.elim hj
  · intro u v j hj same
    rw [← P.pos_name j] at hj same ⊢
    rw [P.univ_pos] at hj
    rw [A.play_pos,A.play_pos]
    generalize P.name j = x at *
    cases x with
    | arg | ret | fit => rfl
    | alpha | beta => exact (hj trivial).elim
    | gamma i z =>
      exact same (P.pos (.beta i (A.copy i z))) ((P.univ_pos _).mpr trivial)
        (P.before (Var.copy_earlier i _ _))

theorem play_fixed (g : P.Indices) (out : P.Ty) (u : P.Valuation) :
    A.play g out (A.play g out u) = A.play g out u := by
  funext j
  rw [← P.pos_name j,A.play_pos,A.play_pos]
  cases P.name j <;> simp [action]

theorem eval_rhs (v : P.Valuation) (ρ : H → P.Ty) (x : P.Var) :
    (A.rhs Q t x).eval (Sum.elim v ρ) =
      A.action (fun i => (Q i).eval ρ) (t.eval ρ) v x := by
  cases x <;> simp [action,rhs,eval_sub,eval]

theorem install_eq (v : P.Valuation) (ρ : H → P.Ty) :
    Holds (A.install Q t) (Sum.elim v ρ) ↔ v = A.play (fun i => (Q i).eval ρ) (t.eval ρ) v := by
  have cover : ∀ j : P.Id, j ∈ List.ofFn (fun i : P.Id => i) :=
    fun j => List.mem_ofFn.mpr ⟨j,rfl⟩
  rw [install,holds_equations cover,funext_iff]
  simp only [play,A.eval_rhs]

theorem valid : Valid P.univ (A.install Q t) := by
  intro ρ
  refine ⟨_,A.play_legal (fun i => (Q i).eval ρ) (t.eval ρ),?_⟩
  intro u
  exact (A.install_eq Q t _ _).mpr (A.play_fixed _ _ _).symm

theorem projects_iff (v : P.Valuation) :
    projects (A.install Q t) v ↔
    ∃ ρ u, v = A.play (fun x => (Q x).eval ρ) (t.eval ρ) u := by
  constructor
  · rintro ⟨ρ,h⟩
    exact ⟨ρ,v,(A.install_eq Q t _ ρ).mp h⟩
  · rintro ⟨ρ,u,rfl⟩
    exact ⟨ρ,(A.install_eq Q t _ _).mpr (A.play_fixed _ _ _).symm⟩

end
end JCA.Programs.Compiles
