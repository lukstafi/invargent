import JCA.PurePin.Necessary

namespace JCA.PurePin
open Pattern Partition LinearExamples
open GroundPin renaming Alphabet → Kit
variable {S H : Type} {rank : S → Nat}

variable {X Y Z : Type} {D C : Edges X} {h s : X → Nat} {f : X → Y}

theorem Forces.map (force : Forces D C f) (g : Y → Z) :
    Forces D C (g ∘ f) := fun p => force (p ∘ g)

theorem Forces.extend (force : Forces D C f) (g : Y → Z) (pre : Equal D (g ∘ f)) :
    Equal C (g ∘ f) := by
  classical
  intro e m
  let cut (x : Y) := decide (g x = g (f e.2))
  have yes : Equal D (cut ∘ f) := by
    intro a ma
    unfold cut
    simp only [Function.comp_apply]
    have eq : g (f a.1) = g (f a.2) := pre a ma
    rw [eq]
  have h := force cut yes e m
  simp only [Function.comp_apply,cut,decide_eq_true_eq,decide_true] at h
  exact h

def label (h s : X → Nat) (x : X) := h x + s x

def Placement (D C : Edges X) (h : X → Nat) :=
  ∃ s, Equal D s ∧ Equal C s ∧ Forces D C (label h s)

theorem translate {A : Kit rank} {xs : List X} (all : ∀ x, x ∈ xs)
    (yes : Problem A D C h) : Placement D C h := by
  obtain ⟨l,d,c,force⟩ := required yes
  let m := (xs.map l).sum
  let s (x) := m - l x
  refine ⟨s,fun e me => congrArg (m - ·) (d _ me),fun e me => congrArg (m - ·) (c _ me),?_⟩
  have same : label h s = (fun k : Int => (k+m).toNat) ∘ diff h l := by
    funext x
    have le : l x ≤ m := in_sum (List.mem_map.mpr ⟨x,all x,rfl⟩)
    simp only [label,Function.comp_apply,s,diff]
    omega
  rw [same]
  exact force.map _

variable (A : Kit rank)

def plan (h s : X → Nat) (x : X) : Pattern rank Nat :=
  A.build (h x) (hole (label h s x))

theorem high (h s : X → Nat) : inst (plan A h s) (A.spine ∘ h) :=
  ⟨fun _ => A.base,fun x => by rw [plan,A.eval_build]; rfl⟩

theorem low {xs : List X} (all : ∀ x, x ∈ xs) (h : X → Nat) (ed : Equal D s) :
    ∃ v, inst (plan A h s) v ∧ Holds (terms rank D) v := by
  let m := (xs.map (label h s)).sum
  let v x := A.spine (m - s x)
  refine ⟨v,⟨fun k => A.spine (m - k),fun x => ?_⟩,(holds D _).mpr
    (fun e me => congrArg (fun k => A.spine (m-k)) (ed _ me))⟩
  have le : label h s x ≤ m := in_sum (List.mem_map.mpr ⟨x,all x,rfl⟩)
  rw [plan,A.eval_build,eval,A.tower_spine]
  unfold v
  unfold label at *
  exact congrArg A.spine (by omega)

end JCA.PurePin
