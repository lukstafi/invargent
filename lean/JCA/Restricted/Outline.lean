import JCA.Restricted.Flat

namespace JCA.Restricted.Flat
open Programs Pattern

variable {S X Y H B : Type} {r : S → Nat} (P : Program r X)

abbrev Name := X ⊕ ((i : Bool) × P.γ i)

def public (x : X) : P.Term (Name P) := hole (.inl x)
def name (i : Bool) (y : P.γ i) : P.Term (Name P) := hole (.inr ⟨i,y⟩)

def visible (i : Bool) :=
  P.xs.items.map fun x => Eqn.mk (public P x) ((skeleton P (good P i x)).sub (name P i))

def field (i : Bool) (y : P.β i) (f : P.γ i → P.Term Y) :=
  (skeleton P (use P i y)).sub f

variable [∀ i, DecidableEq (P.β i)]

def hidden (i : Bool) (y : P.β i) :=
  !P.xs.items.any fun x => decide (y ∈ (intro P i x).vars)

theorem hidden_iff (i : Bool) (y : P.β i) : hidden P i y = true ↔ Hidden P i y := by
  simp [hidden,Hidden,P.xs.complete,mem_vars]

def extra (i : Bool) :=
  ((P.beta i).items.filter (hidden P i)).map fun y =>
    Eqn.mk P.result (field P i y (name P i))

def equations : Constraint P.rank (Name P) :=
  [false,true].flatMap fun i => visible P i ++ extra P i

theorem equation_sat (flat : Tests P) {Q : X → P.Term H} (ok : Accept P Q) :
    ∃ θ, Holds (equations P) θ ∧ ∀ x, θ (.inl x) = outline P (Q x) := by
  let c := fun i => (capped P flat ok i).choose
  have shown (i x) : outline P (Q x) = project P ((good P i x).eval (c i)) :=
    (capped P flat ok i).choose_spec.1 x
  have fixed (i y) : Hidden P i y → (use P i y).eval (c i) = P.R :=
    (capped P flat ok i).choose_spec.2 y
  refine ⟨Sum.elim (fun x => outline P (Q x))
    (fun z => project P (c z.1 z.2)),?_,fun _ => rfl⟩
  intro e m
  obtain ⟨i,_,m⟩ := List.mem_flatMap.mp m
  rcases List.mem_append.mp m with a|a
  · obtain ⟨x,_,rfl⟩ := List.mem_map.mp a
    simp only [public,name,eval_sub,eval,Sum.elim_inl,Sum.elim_inr,skeleton_eval]
    exact shown i x
  · obtain ⟨y,mem,rfl⟩ := List.mem_map.mp a
    have h := (hidden_iff P i y).mp (List.mem_filter.mp mem).2
    simp only [Program.result_eval,field,name,eval_sub,eval,Sum.elim_inr,skeleton_eval,fixed i y h]
    rfl

def Common (M : X → P.Term B) (σ : ∀ i, P.γ i → P.Term B) :=
  ∀ i, (∀ x, M x = (skeleton P (good P i x)).sub (σ i)) ∧
    ∀ y, Hidden P i y → P.result = field P i y (σ i)

theorem common {μ : Name P → P.Term (Name P)} (h : Unifies (equations P) μ) :
    Common P (fun x => μ (.inl x)) (fun i y => μ (.inr ⟨i,y⟩)) := by
  intro i
  have both : i ∈ [false,true] := by cases i <;> simp
  constructor
  · intro x
    have eq := h _ (List.mem_flatMap.mpr ⟨i,both,List.mem_append_left _
      (List.mem_map.mpr ⟨x,P.xs.complete x,rfl⟩)⟩)
    simp only [public,name,sub,sub_sub] at eq
    exact eq
  · intro y absent
    have eq := h _ (List.mem_flatMap.mpr ⟨i,both,List.mem_append_right _
      (List.mem_map.mpr ⟨y,List.mem_filter.mpr
        ⟨(P.beta i).complete _,(hidden_iff _ _ _).mpr absent⟩,rfl⟩)⟩)
    have identity : P.result.sub μ = P.result := by
      simp only [Program.result,sub]
      congr 1; funext j; exact nomatch j
    simp only [name,field,identity,sub_sub,sub] at eq
    exact eq

end JCA.Restricted.Flat
