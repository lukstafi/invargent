import JCA.Restricted.Linear

namespace JCA.Restricted
open Programs Pattern
variable {S H B Y : Type} {r : S → Nat}

/-- Two values indistinguishable at every constructor position of p. -/
inductive Same : Pattern r H → Tree r → Tree r → Prop
  | refl (p t) : Same p t t
  | any (x t u) : Same (.hole x) t u
  | node (s : S) {p : Fin (r s) → Pattern r H} {g h : Fin (r s) → Tree r}
      (all : ∀ i, Same (p i) (g i) (h i)) : Same (.node s p) (.node s g) (.node s h)

theorem Same.observed {p : Pattern r H} {t u} (h : Same p t u) :
    Sees p t ↔ Sees p u := by
  induction h with
  | refl | any => rfl
  | node s _ ih => rw [sees_node,sees_node]; exact forall_congr' ih

theorem Same.prefix (p : Pattern r H) (σ : H → Pattern r B) {t u}
    (h : Same (p.sub σ) t u) : Same p t u := by
  induction p generalizing t u with
  | hole => exact .any ..
  | node s args ih =>
    rw [sub] at h
    cases h with
    | refl => exact .refl ..
    | node _ all => exact .node _ (fun j => ih j (all j))

def erase (p : Pattern r H) := p.sub (fun _ => hole ())

variable [DecidableEq S]

/-- Overlay the two successful shapes. At a conflict, a candidate
    witnessing both must cut at this position, so either side will do. -/
def overlay : Pattern r H → Pattern r B → Pattern r Unit
  | .hole _,q => erase q
  | .node s p,.hole _ => erase (.node s p)
  | .node s p,.node t q =>
    if h : t = s then
      let f : Fin (r s) → Pattern r B := h ▸ q
      .node s (fun j => overlay (p j) (f j))
    else erase (.node s p)

inductive Cut : Pattern r H → Pattern r B → Prop
  | leaf (x p) : Cut (.hole x) p
  | node (s : S) {p : Fin (r s) → Pattern r H} {m : Fin (r s) → Pattern r B}
      (each : ∀ j, Cut (p j) (m j)) : Cut (.node s p) (.node s m)

/-- Keep observed constructors. Preserve the old holes and replace
    unobserved subtrees by a fresh parameter. -/
theorem trim (a : Pattern r H) (b : Pattern r B) (t : Pattern r Y)
    (θ ρ : Y → Tree r) (l : Sees a (t.eval θ)) (u : Sees b (t.eval ρ)) :
    ∃ p : Pattern r (Option Y), Cut p (overlay a b) ∧
      ∀ δ : Option Y → Tree r,
        Same a (t.eval (fun y => δ (some y))) (p.eval δ) ∧
        Same b (t.eval (fun y => δ (some y))) (p.eval δ) := by
  induction t generalizing a b with
  | hole y => exact ⟨hole (some y),.leaf ..,fun _ => ⟨.refl ..,.refl ..⟩⟩
  | node s args ih =>
    cases a with
    | hole x =>
      cases b with
      | hole y => exact ⟨hole none,.leaf ..,fun _ => ⟨.any ..,.any ..⟩⟩
      | node j q =>
        have head : s = j := by
          obtain ⟨_,eq,_⟩ := u
          exact (Tree.node.inj eq).1
        subst j
        rw [eval,sees_node] at u
        have h (i) := ih i (hole x) (q i) trivial (u i)
        refine ⟨node s fun i => (h i).choose,?_,fun δ => ⟨.any ..,.node s ?_⟩⟩
        · exact .node s (fun i => (h i).choose_spec.1)
        · exact fun i => ((h i).choose_spec.2 δ).2
    | node j p =>
      have head : s = j := by
        obtain ⟨_,eq,_⟩ := l
        exact (Tree.node.inj eq).1
      subst j
      rw [eval,sees_node] at l
      cases b with
      | hole y =>
        have h (i) := ih i (p i) (hole y) (l i) trivial
        refine ⟨node s fun i => (h i).choose,?_,fun δ => ⟨.node s ?_,.any ..⟩⟩
        · apply Cut.node
          intro i
          have m := (h i).choose_spec.1
          have e (t : Pattern r H) : overlay t (hole y) = erase t := by cases t <;> rfl
          exact (congrArg (Cut (h i).choose) (e _)).mp m
        · exact fun i => ((h i).choose_spec.2 δ).1
      | node k q =>
        have head : s = k := by
          obtain ⟨_,eq,_⟩ := u
          exact (Tree.node.inj eq).1
        subst k
        rw [eval,sees_node] at u
        have h (i) := ih i (p i) (q i) (l i) (u i)
        rw [overlay,dif_pos rfl]
        exact ⟨node s fun i => (h i).choose,.node _ (fun i => (h i).choose_spec.1),fun δ =>
          ⟨.node s (fun i => ((h i).choose_spec.2 δ).1),
           .node s (fun i => ((h i).choose_spec.2 δ).2)⟩⟩

end JCA.Restricted
