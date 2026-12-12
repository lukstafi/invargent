import JCA.Maximal.Order

namespace JCA.Maximal
open Pattern
variable {S X Y H : Type} {rank : S → Nat} {n : Nat}
  [DecidableEq S]

abbrev Disagreement (rank : S → Nat) (X Y : Type) := Pattern rank X × Pattern rank Y

/-- Least general generalization. Identical disagreement pairs share
    one residual, even when they occur in different coordinates. -/
def lgg : Pattern rank X → Pattern rank Y → Pattern rank (Disagreement rank X Y)
  | .node g ps, .node f qs =>
    if h : f = g then
      let ys : Fin (rank g) → Pattern rank Y := h ▸ qs
      .node g (fun i => lgg (ps i) (ys i))
    else .hole (.node g ps,.node f qs)
  | p, q => .hole (p,q)

theorem lgg_node {g : S} (ps : Fin (rank g) → Pattern rank X)
    (qs : Fin (rank g) → Pattern rank Y) :
    lgg (node g ps) (node g qs) = node g (fun i => lgg (ps i) (qs i)) := by
  rw [lgg,dif_pos rfl]

theorem lgg_spec (p : Pattern rank X) (q : Pattern rank Y) :
    (lgg p q).sub Prod.fst = p ∧ (lgg p q).sub Prod.snd = q := by
  induction p generalizing q with
  | hole => exact ⟨rfl,rfl⟩
  | node g ps ih =>
    cases q with
    | hole => exact ⟨rfl,rfl⟩
    | node f qs =>
      by_cases h : f = g
      · subst f
        rw [lgg_node,sub,sub]
        exact ⟨congrArg (node g) (funext fun i => (ih i (qs i)).1),
          congrArg (node g) (funext fun i => (ih i (qs i)).2)⟩
      · rw [lgg,dif_neg h]
        exact ⟨rfl,rfl⟩

theorem lgg_sub (t : Pattern rank H) (σ : H → Pattern rank X) (τ : H → Pattern rank Y) :
    lgg (t.sub σ) (t.sub τ) = t.sub (fun h => lgg (σ h) (τ h)) := by
  induction t with
  | hole => rfl
  | node g ps ih =>
    rw [sub,sub,lgg_node,sub]
    exact congrArg (node g) (funext ih)

def join (P : Tuple rank n X) (Q : Tuple rank n Y) : Tuple rank n (Disagreement rank X Y) :=
  fun i => lgg (P i) (Q i)

theorem join_bounds (A : Alphabet rank) (P : Tuple rank n X) (Q : Tuple rank n Y) :
    Above (inst (join P Q)) (inst P) ∧ Above (inst (join P Q)) (inst Q) :=
  ⟨(match_iff A ..).mpr ⟨Prod.fst,fun i => (lgg_spec (P i) (Q i)).1⟩,
   (match_iff A ..).mpr ⟨Prod.snd,fun i => (lgg_spec (P i) (Q i)).2⟩⟩

theorem join_iff (A : Alphabet rank) (T : Tuple rank n H)
    (P : Tuple rank n X) (Q : Tuple rank n Y) :
    Above (inst T) (inst (join P Q)) ↔ Above (inst T) (inst P) ∧ Above (inst T) (inst Q) := by
  constructor
  · exact fun h => ⟨h.trans (join_bounds A P Q).1,h.trans (join_bounds A P Q).2⟩
  · rintro ⟨left,right⟩
    obtain ⟨σ,e⟩ := (match_iff A ..).mp left
    obtain ⟨τ,d⟩ := (match_iff A ..).mp right
    refine (match_iff A ..).mpr ⟨fun h => lgg (σ h) (τ h),?_⟩
    intro i
    rw [← lgg_sub,e,d]
    rfl

end JCA.Maximal
