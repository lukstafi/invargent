import JCA.Restricted.Slice

namespace JCA.Restricted.Flat
open Programs Pattern

variable {S X Y H B : Type} {r : S → Nat} (P : Program r X)

variable {M : X → P.Term B} {σ : ∀ i, P.γ i → P.Term B} (same : Common P M σ)

include same in
theorem align (i : Bool) (x : X) :
    M x = (skeleton P (intro P i x)).sub (fun y => field P i y (σ i)) := by
  rw [(same i).1 x]
  change (skeleton P ((intro P i x).sub (use P i))).sub (σ i) = _
  rw [skeleton_sub,sub_sub]; rfl

variable [DecidableEq S]

include same in
theorem map_K (i : Bool) (a : P.Ty) (b : P.β i → P.Ty) :
    (fun x => slice P a (M x) (P.introIndices i b x)) =
    P.introIndices i (fun y => slice P a (field P i y (σ i)) (b y)) := by
  funext x
  rw [align _ same i x]
  exact slice_eval _ _ _ _ _

include same in
theorem reflect_K (flat : Tests P) (i : Bool) (a : P.Ty) (g : P.Indices)
    (b : P.β i → P.Ty)
    (h : (fun x => slice P a (M x) (g x)) = P.introIndices i b) :
    ∃ d, g = P.introIndices i d ∧ ∀ y, slice P a (field P i y (σ i)) (d y) = b y := by
  classical
  have instG : inst (intro P i) g := by
    apply (inst_iff P.R P.xs _ (flat i).1 g).mpr
    intro x
    have hx : slice P a (M x) (g x) = (intro P i x).eval b := congrFun h x
    rw [align _ same i x] at hx
    have le := (flat i).2 x
    cases e : intro P i x with
    | hole => trivial
    | node s p =>
      rw [e] at le
      rw [e,skeleton,if_pos (nullary le),sub_result,slice_result] at hx
      rw [hx]
      exact seen _ _
  obtain ⟨d,e⟩ := instG
  let u : P.β i → P.Ty := fun y => if Hidden P i y then b y else d y
  have eq : g = P.introIndices i u := by
    funext x
    exact (e x).trans (congr_eval _ fun y o =>
      (if_neg (show ¬ Hidden P i y from fun bad => bad ⟨x,o⟩)).symm)
  refine ⟨u,eq,fun y => ?_⟩
  by_cases unused : Hidden P i y
  · simp only [← (same i).2 y unused,u,if_pos unused,slice_result]
  · obtain ⟨x,hx⟩ := Classical.byContradiction (fun k => unused k)
    rw [eq,map_K _ same] at h
    exact recover hx (congrFun h x)

include same in
theorem sliced (flat : Tests P) {Q : X → P.Term H} (ok : Accept P Q)
    (f : inst M (fun x => outline P (Q x))) :
    Accept P (fun x => cut P (M x) (Q x)) := by
  obtain ⟨θ,f⟩ := f
  have eq (δ : Option H → P.Ty) (x : X) := (cut_spec P _ _ θ (f x)).2 δ
  intro i
  constructor
  · obtain ⟨g,⟨ρ,e⟩,b,h⟩ := (ok i).1
    let δ : Option H → P.Ty := fun z => z.elim P.R ρ
    refine ⟨_,⟨δ,fun _ => rfl⟩,fun y => slice P (δ none) (field P i y (σ i)) (b y),?_⟩
    intro x
    dsimp only
    rw [eq]
    have old : (Q x).eval (fun y => δ (some y)) = P.introIndices i b x :=
      (e x).symm.trans (h x)
    rw [old]
    exact congrFun (map_K P same i _ b) x
  · rintro _ ⟨δ,e⟩ b rfl
    let g := fun x => (Q x).eval (fun y => δ (some y))
    have applyK : (fun x => slice P (δ none) (M x) (g x)) = P.introIndices i b :=
      funext fun x => (eq δ x).symm.trans (e x).symm
    obtain ⟨d,h,k⟩ := reflect_K P same flat i _ g b applyK
    obtain ⟨c,u⟩ := (ok i).2 g ⟨_,fun _ => rfl⟩ d h
    refine ⟨fun y => slice P (δ none) (σ i y) (c y),fun y => ?_⟩
    rw [← k y,u y,field,slice_eval]

end JCA.Restricted.Flat
