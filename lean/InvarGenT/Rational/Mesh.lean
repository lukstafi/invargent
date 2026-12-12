import InvarGenT.Rational.Scale
import InvarGenT.Rational.Continuity
import InvarGenT.Rational.Polarity

namespace InvarGenT.Rational

namespace Axis
variable {A : Axis} {x y ε : A.V} {d c : Int}

/-- A slab of width 1/d. Taking its lower side open lets every point,
    including a mesh point, select its own slab by the ceiling. -/
def Slab (A : Axis) (d c : Int) (x : A.V) :=
  A.le (A.mul d x) (A.cast c) ∧ ¬ A.le (A.mul d x) (A.cast (c-1))

theorem home (A : Axis) (d : Int) (x : A.V) :
    A.Slab d (A.ceil (A.mul d x)) x := by
  rw [Slab,A.ceil_le,A.ceil_le]; omega

theorem slab_near (positive : 0 < d) (fine : A.le (A.cast 1) (A.mul d ε))
    (u : A.Slab d c x) (v : A.Slab d c y) : A.Near ε x y := by
  have one {s t : A.V} (a : A.Slab d c s) (b : A.Slab d c t) :
      A.le (A.sub s t) ε := by
    rw [A.sub_le,← A.scale positive,A.mul_add]
    have eq : A.cast c = A.add (A.cast 1) (A.cast (c-1)) := by
      rw [A.cast_add,show 1+(c-1) = c by omega]
    apply A.trans a.1
    rw [eq]
    exact A.add_le fine (A.strict_of_not b.2)
  exact ⟨one u v,one v u⟩

end Axis

namespace Formula
variable {Γ : Type} {A : Axis}

def mesh (A : Axis) (ρ : Nat → A.V) (d : Int) : List Nat → Formula Γ
  | [] => .test fun _ => True
  | i :: is =>
    let t := Linear.scale d (.var i)
    let c := A.ceil (A.mul d (ρ i))
    .both (.both (.cmp t (fun _ => c)) (.neg (.cmp t (fun _ => c-1)))) (mesh A ρ d is)

theorem mesh_iff (A : Axis) (ρ : Nat → A.V) (d : Int) (is : List Nat)
    (τ : Nat → A.V) (σ : Γ) :
    (mesh A ρ d is).holds A τ σ ↔
      ∀ i ∈ is, A.Slab d (A.ceil (A.mul d (ρ i))) (τ i) := by
  induction is with
  | nil => simp [mesh,holds]
  | cons i is ih =>
    rw [mesh,holds,List.forall_mem_cons]
    exact and_congr Iff.rfl ih

theorem mesh_point (A : Axis) (ρ : Nat → A.V) (d : Int) (is : List Nat) (σ : Γ) :
    (mesh A ρ d is).holds A ρ σ :=
  (mesh_iff ..).mpr (fun _ _ => A.home _ _)

theorem mesh_near {ρ : Nat → A.V} {d : Int} {is : List Nat} {ε : A.V}
    {τ : Nat → A.Q.V} {σ : Γ}
    (pos : 0 < d) (fine : A.le (A.cast 1) (A.mul d ε))
    (h : (mesh A ρ d is).holds A.Q τ σ) :
    ∀ i ∈ is, A.Near ε (ρ i) (A.embed (τ i)) := by
  have real := (rational_iff A _ σ τ).mp h
  exact fun i m => Axis.slab_near pos fine (A.home _ _) ((mesh_iff ..).mp real i m)

end Formula
end InvarGenT.Rational
