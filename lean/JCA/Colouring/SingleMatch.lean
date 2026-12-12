import JCA.Colouring.SingleCuts

namespace JCA.Colouring.Single
open Pattern
variable {S X R : Type} {rank : S → Nat} [DecidableEq S] [DecidableEq X]

/-- Subtrees of the target at the positions occupied by x in the
    template. A clash may give no proposals. We check the candidate
    against all equations at the end. -/
def proposals (x : X) : Mixed rank X R → Pattern rank R → List (Pattern rank R)
  | .hole (.inl y), t => if x = y then [t] else []
  | .hole (.inr _), _ => []
  | .node _ _, .hole _ => []
  | .node g args, .node h ts =>
    if eq : h = g then
      let ys : Fin (rank g) → Pattern rank R := eq ▸ ts
      (List.ofFn fun i => proposals x (args i) (ys i)).flatten
    else []

variable {β : X → Pattern rank R}

theorem proposals_iff (x : X) (p : Mixed rank X R) (t : Pattern rank R) :
    t ∈ proposals x p (fill β p) ↔ occurs (.inl x) p ∧ t = β x := by
  induction p with
  | hole z =>
    cases z with
    | inl y =>
      by_cases h : x = y <;> simp [proposals,occurs,fill,sub,h]
    | inr => simp [proposals,occurs]
  | node g args ih =>
    rw [show fill β (.node g args) = .node g (fun i => fill β (args i)) from rfl,proposals]
    simp only [dite_true,List.mem_flatten,List.mem_ofFn,occurs]
    constructor
    · rintro ⟨_,⟨i,rfl⟩,h⟩
      obtain ⟨hx,he⟩ := (ih i).mp h
      exact ⟨⟨i,hx⟩,he⟩
    · rintro ⟨⟨i,h⟩,eq⟩
      exact ⟨_,⟨i,rfl⟩,(ih i).mpr ⟨h,eq⟩⟩

variable (base : Tree rank) (G : Pattern rank R) (ts : List (Mixed rank X R))

def requirements (x : X) :=
  (ts.flatMap (cuts G)).flatMap fun p => proposals x p G

def candidate (x : X) := (requirements G ts x).head?.getD (lift base)

theorem forced (ok : ∀ x, Generated G (β x))
    (good : ∀ p ∈ ts, Generated G (fill β p)) (x : X)
    (t : Pattern rank R) (mem : t ∈ requirements G ts x) : t = β x := by
  obtain ⟨q,mq,h⟩ := List.mem_flatMap.mp mem
  obtain ⟨p,mp,hq⟩ := List.mem_flatMap.mp mq
  have eq := (cuts_iff ok p).mp (good p mp) q hq
  rw [← eq] at h
  exact ((proposals_iff x q t).mp h).2

theorem candidate_ok (ok : ∀ x, Generated G (β x))
    (good : ∀ p ∈ ts, Generated G (fill β p)) (x : X) :
    Generated G (candidate base G ts x) := by
  rw [candidate]
  cases h : requirements G ts x with
  | nil => exact ground G base
  | cons y ys =>
    have eq := forced G ts ok good x y (by rw [h]; exact .head _)
    exact eq.symm ▸ ok x

theorem candidate_good (ok : ∀ x, Generated G (β x))
    (good : ∀ p ∈ ts, Generated G (fill β p)) (p : Mixed rank X R) (mp : p ∈ ts) :
    Generated G (fill (candidate base G ts) p) := by
  apply (cuts_iff (candidate_ok base G ts ok good) p).mpr
  intro q hq
  have eq := (cuts_iff ok p).mp (good p mp) q hq
  refine Eq.trans ?_ eq
  apply congr_sub
  rintro (x|r) h
  · have req : β x ∈ requirements G ts x := by
      apply List.mem_flatMap.mpr
      refine ⟨q,List.mem_flatMap.mpr ⟨p,mp,hq⟩,?_⟩
      rw [← eq]
      exact (proposals_iff x q _).mpr ⟨h,rfl⟩
    change candidate base G ts x = β x
    rw [candidate]
    cases a : requirements G ts x with
    | nil => rw [a] at req; contradiction
    | cons y ys => exact forced G ts ok good x y (by rw [a]; exact .head _)
  · rfl

end JCA.Colouring.Single
