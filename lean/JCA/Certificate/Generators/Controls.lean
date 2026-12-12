import JCA.Certificate.Generators.Reconstruction

namespace JCA.Certificate.Generators.Controls
open Pattern

def arity (g : Bool) : Nat := if g then 1 else 0
def μ : Bodies arity 3 := fun _ => hole 0
def f (i : Fin 3) : Term arity 3 := node true (fun _ => hole i)
def recorded := [f 0]

theorem omitted {i : Fin 3} (h : i ≠ 0) : f i ∉ recorded := by
  intro mem
  have eq : f i = f 0 := List.mem_singleton.mp mem
  exact h (Pattern.hole.inj (congrFun (eq_of_heq (Pattern.node.inj eq).2) ⟨0,by decide⟩))

theorem same_value (R : Rebuild μ recorded) (i : Fin 3) :
    (R.change (f i)).sub R.ν = f 0 := by
  have kept : R.change (f 0) = f 0 := by
    unfold f
    rw [R.node (by exact List.mem_singleton.mpr rfl)]
    simp only [R.hole]
  have rigid : R.ν 0 = hole 0 := (R.inputs 0).trans (R.rigid 0)
  rw [R.eval,show (f i).sub μ = (f 0).sub μ from rfl,← R.eval,kept]
  simp only [f,sub,rigid]

theorem forced (R : Rebuild μ recorded) (i : Fin 3) : occurs i (R.change (f i)) := by
  have h : occurs 0 ((R.change (f i)).sub R.ν) := by
    rw [same_value]
    exact ⟨⟨0,by decide⟩,rfl⟩
  obtain ⟨x,hx,_⟩ := (occurs_sub _ _ _).mp h
  obtain ⟨_,hi⟩ := R.scope hx
  exact (show x = i from hi) ▸ hx

/-- Only f(x₀) is inspected. Both omitted terms have the same value
    f(x₀) under μ and after reconstruction. A shared expression would
    have to read x₁ while remaining inside the scope containing only x₂. -/
theorem distinct_placeholders (R : Rebuild μ recorded) :
    f 1 ∉ recorded ∧ f 2 ∉ recorded ∧ (f 1).sub μ = (f 2).sub μ ∧
    (R.change (f 1)).sub R.ν = (R.change (f 2)).sub R.ν ∧
    R.change (f 1) ≠ R.change (f 2) := by
  refine ⟨omitted (by decide),omitted (by decide),rfl,
    (same_value R 1).trans (same_value R 2).symm,?_⟩
  intro eq
  have reads := forced R 1
  rw [eq] at reads
  obtain ⟨_,h⟩ := R.scope reads
  exact (by decide : (1 : Fin 3) ≠ 2) h

theorem realizable : Nonempty (Rebuild μ recorded) :=
  ⟨reconstruction ⟨false,rfl⟩ μ recorded⟩

end JCA.Certificate.Generators.Controls
