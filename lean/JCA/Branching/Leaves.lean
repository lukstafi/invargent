import JCA.Branching.Reduction

namespace JCA.Branching
open Pattern

variable {S X H : Type} {r : S → Nat} {a : Tree r}

/-- There is a unique constant and its ground value is a. -/
def Sole (a : Tree r) :=
  ∀ s, r s = 0 → ∀ args, Tree.node s args = a

def NoBinary (r : S → Nat) := ∀ s, r s ≠ 2

namespace Sole

/-- Replace one selected child. The new pattern matches the original
    tree exactly when that child does. -/
theorem splice {s : S} (args : Fin (r s) → Tree r) (i : Fin (r s))
    (q : Pattern r X) :
    ∃ p : Pattern r X, ∀ θ, p.eval θ = .node s args ↔ q.eval θ = args i := by
  refine ⟨.node s (fun j => if j = i then q else lift (args j)),?_⟩
  intro θ
  rw [eval]
  constructor
  · intro eq
    simpa using congrFun (eq_of_heq (Tree.node.inj eq).2) i
  · intro hit
    congr 1; funext j
    split
    · rename_i eq; subst j; exact hit
    · exact eval_lift _ _

theorem one (unique : Sole a) (t : Tree r) (x : X) :
    ∃ p : Pattern r X, ∀ θ, p.eval θ = t ↔ θ x = a := by
  induction t with
  | node s args ih =>
    by_cases zero : r s = 0
    · exact ⟨hole x, fun _ => by rw [unique s zero args,eval]⟩
    let i : Fin (r s) := ⟨0,Nat.pos_of_ne_zero zero⟩
    obtain ⟨q,hq⟩ := ih i
    obtain ⟨p,hp⟩ := splice args i q
    exact ⟨p,fun θ => (hp θ).trans (hq θ)⟩

/-- Three disjoint child trees each contain a leaf equal to a. -/
theorem branch (unique : Sole a) {s : S} (wide : 3 ≤ r s) (args : Fin (r s) → Tree r)
    (x y z : X) :
    ∃ p : Pattern r X, ∀ θ, p.eval θ = .node s args ↔ θ x = a ∧ θ y = a ∧ θ z = a := by
  let pick := fun i : Fin (r s) => if i.val = 0 then x else if i.val = 1 then y else z
  have mark := fun i => unique.one (args i) (pick i)
  refine ⟨node s (fun i => (mark i).choose),?_⟩
  intro θ
  rw [eval]
  constructor
  · intro eq
    have yes (i) := ((mark i).choose_spec θ).mp (congrFun (eq_of_heq (Tree.node.inj eq).2) i)
    exact ⟨yes ⟨0,by omega⟩,yes ⟨1,by omega⟩,yes ⟨2,wide⟩⟩
  · rintro ⟨l,m,n⟩
    congr 1; funext i
    apply ((mark i).choose_spec θ).mpr
    unfold pick
    split
    · exact l
    · split <;> assumption

/-- If the two distinguished arguments have both survived, the first
    branch on their common path has at least three children. -/
theorem three (unique : Sole a) (none : NoBinary r) {p : Pattern r H} {u v : H}
    (different : u ≠ v) (left : occurs u p) (right : occurs v p)
    (x y z : X) :
    ∃ q : Pattern r X, ∀ θ, q.eval θ = p.eval (fun _ => a) ↔
      θ x = a ∧ θ y = a ∧ θ z = a := by
  induction p with
  | hole h => exact (different (Eq.trans left (Eq.symm right))).elim
  | node s args ih =>
    rw [eval]
    by_cases wide : 3 ≤ r s
    · exact unique.branch wide _ x y z
    obtain ⟨i,hi⟩ := left
    obtain ⟨j,hj⟩ := right
    have eq : i = j := by
      have := none s
      omega
    subst j
    obtain ⟨q,hq⟩ := ih i hi hj
    obtain ⟨b,hb⟩ := splice (s := s) (fun j => (args j).eval (fun _ => a)) i q
    exact ⟨b,fun θ => (hb θ).trans (hq θ)⟩

end Sole
end JCA.Branching
