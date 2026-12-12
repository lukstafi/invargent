import JCA.Programs.Example43

namespace JCA.Programs.Replays.Example43
open Pattern

/-- The checker only tests a branch where the second child of F is
    the first index. The scheme itself may keep those independent. -/
def wider : Var → P.Term Var
  | .x => hole .x
  | .y => app P false (hole .z) (hole .y)
  | .z => hole .z

def diagonal : Var → P.Term Bool
  | .x | .z => hole false
  | .y => app P false (hole true) (hole true)

theorem wider_ok : Answers (P.embed D) (P.embed C) (inst wider) := by
  intro i
  constructor
  · refine ⟨_,⟨fun _ => a P i,fun _ => rfl⟩,?_⟩
    simp [wider,eval]
  · rintro g ⟨θ,e⟩ pre
    rw [funext e] at pre ⊢
    simp [wider,eval] at pre ⊢
    exact pre.1

theorem diagonal_ok : Answers (P.embed D) (P.embed C) (inst diagonal) := by
  intro i
  constructor
  · refine ⟨_,⟨fun _ => a P i,fun _ => rfl⟩,?_⟩
    simp [diagonal,eval]
  · rintro g ⟨θ,e⟩ pre
    rw [funext e] at pre ⊢
    simp [diagonal,eval] at pre ⊢
    exact pre.2.symm.trans pre.1

theorem both (Γ : InvarGenT.Env) (inv : InvarGenT.Invariant) :
    Core.LiveType P alphabet Γ inv (P.tag wider) P.result ∧
    Core.LiveType P alphabet Γ inv (P.tag diagonal) P.result :=
  ⟨(Core.fixed_result _ compiled _ _ _).mpr wider_ok,
   (Core.fixed_result _ compiled _ _ _).mpr diagonal_ok⟩

theorem contains (g : P.Indices) (h : inst inferred g) : inst wider g := by
  obtain ⟨θ,e⟩ := h
  refine ⟨fun v => match v with | .z => θ true | _ => θ false,?_⟩
  intro v
  rw [e]
  cases v <;> simp [inferred,wider,eval]

theorem strict : ∃ g, inst wider g ∧ ¬ inst inferred g := by
  let θ : Var → P.Ty := fun v => match v with | .y => a P true | _ => a P false
  refine ⟨_,⟨θ,fun _ => rfl⟩,?_⟩
  rintro ⟨ρ,e⟩
  have hx := e .x
  have hy := e .y
  simp [inferred,wider,θ,eval] at hx hy
  exact roots P (hx.trans hy.2.symm)

variable {H : Type} {Q : Var → P.Term H}

/-- The inferred scheme and the diagonal scheme have no common sound
    generalization. This holds even before requiring liveness. -/
theorem conflict (safe : ∀ g, inst Q g → Holds (P.embed D false) g → Holds (P.embed C false) g)
    (first : ∀ g, inst inferred g → inst Q g)
    (second : ∀ g, inst diagonal g → inst Q g) : False := by
  classical
  obtain ⟨θ,e⟩ := first _ ⟨fun _ => a P false,fun _ => rfl⟩
  obtain ⟨ρ,j⟩ := first _ ⟨fun i => a P i,fun _ => rfl⟩
  obtain ⟨σ,k⟩ := second _ ⟨fun i => a P (!i),fun _ => rfl⟩
  have zero : Monadic.Null (a P false) := by
    intro s args h
    rw [← (Tree.node.inj h).1]
    rfl
  obtain ⟨u,hole⟩ := Monadic.changes zero (roots P) (e .z).symm (j .z).symm
  have hθ : θ u = a P false := by simpa only [hole,eval,inferred] using (e .z).symm
  have hρ : ρ u = a P true := by simpa only [hole,eval,inferred] using (j .z).symm
  have hσ : σ u = a P true := by simpa only [hole,eval,diagonal] using (k .z).symm
  have freeX : ¬ occurs u (Q .x) :=
    fun occ => roots P (hθ.symm.trans ((recover occ ((e .x).symm.trans (j .x))).trans hρ))
  have sameY : (Q .y).eval θ = (Q .y).eval σ := by
    rw [← e,← k]
    simp [inferred,diagonal,eval]
  have freeY : ¬ occurs u (Q .y) :=
    fun occ => roots P (hθ.symm.trans ((recover occ sameY).trans hσ))
  let δ := fun y => if y = u then a P true else θ y
  have keep (v : Var) (absent : ¬ occurs u (Q v)) : (Q v).eval δ = (Q v).eval θ :=
    congr_eval _ fun y occ => if_neg (show y ≠ u from fun h => absent (h ▸ occ))
  have pre' : Holds (P.embed D false) (fun v => (Q v).eval δ) := by
    rw [pre,keep .x freeX,keep .y freeY,← e,← e]
    simp [inferred,eval]
  have bad := safe _ ⟨δ,fun _ => rfl⟩ pre'
  rw [post,hole,eval] at bad
  exact roots P (by simpa [δ] using bad.symm)

theorem no_principal {B : Type} (E : Constraint P.rank (Var ⊕ B))
    (ok : Answers (P.embed D) (P.embed C) (projects E))
    (first : ∀ g, inst inferred g → projects E g)
    (second : ∀ g, inst diagonal g → projects E g) : False := by
  obtain ⟨Q,pres⟩ := presents_of_sat (first _ ⟨fun _ => P.R,fun _ => rfl⟩)
  rw [pres.eq] at ok first second
  exact conflict (ok false).2 first second

theorem no_principal_solution {B : Type} {F : Constraint P.rank (P.Id ⊕ B)}
    (ok : P.Solution F)
    (first : ∀ g, inst inferred g → P.Pair F (P.T g) P.R)
    (second : ∀ g, inst diagonal g → P.Pair F (P.T g) P.R) : False := by
  obtain ⟨Q,a,eq⟩ := compiled.exact_argument ok
  have has (g) (h : P.Pair F (P.T g) P.R) : inst Q g := by
    obtain ⟨v,hv,same⟩ := (eq _).mp ⟨_,h⟩
    exact (P.T_inj.mp same).symm ▸ hv
  exact conflict (a false).2 (fun g f => has g (first g f)) (fun g f => has g (second g f))

end JCA.Programs.Replays.Example43
