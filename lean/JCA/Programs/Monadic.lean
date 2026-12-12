import JCA.Programs.Compile

namespace JCA.Programs.Monadic
open Pattern

variable {S X : Type} {r : S → Nat}

def Null (t : Tree r) := ∀ g args, t = .node g args → r g = 0

theorem leaf {t : Pattern r X} {θ : X → Tree r} {x}
    (h : Null (t.eval θ)) (occ : occurs x t) : t = .hole x := by
  cases t with
  | hole y => rw [show x = y from occ]
  | node g args =>
    obtain ⟨i,_⟩ := occ
    have lt := i.isLt
    have zero := h g _ rfl
    omega

theorem changes {t : Pattern r X} {ρ θ : X → Tree r} {a b : Tree r}
    (zero : Null a) (diff : a ≠ b) (l : t.eval ρ = a) (k : t.eval θ = b) :
    ∃ x, t = .hole x := by
  cases t with
  | hole y => exact ⟨y,rfl⟩
  | node g args =>
    have empty := zero g _ l.symm
    apply False.elim
    apply diff
    rw [← l,← k,eval,eval]
    congr 1
    funext i
    have := i.isLt
    omega

/-- On a monadic signature a term has at most one variable occurrence. -/
theorem unique (unary : ∀ s, r s ≤ 1) {t : Pattern r X} {x y}
    (hx : occurs x t) (hy : occurs y t) : x = y := by
  induction t with
  | hole z => exact (show x = z from hx).trans (show y = z from hy).symm
  | node g args ih =>
    obtain ⟨i,mem⟩ := hx
    obtain ⟨j,next⟩ := hy
    have same : i = j := by have := unary g; omega
    subst j
    exact ih i mem next

/-- If both sides have a variable instantiated by a constant, equality
    identifies the constants at the ends of the two unary chains. -/
theorem cancel (unary : ∀ s, r s ≤ 1) {p q : Pattern r X} {θ : X → Tree r} {x y}
    (hx : occurs x p) (hy : occurs y q) (a : Null (θ x)) (b : Null (θ y))
    (same : p.eval θ = q.eval θ) : θ x = θ y := by
  induction p generalizing q with
  | hole u =>
    obtain rfl := (show x = u from hx)
    have eq := leaf (θ := θ) (t := q) (by rw [← same]; exact a) hy
    rw [eq] at same
    exact same
  | node g args ih =>
    cases q with
    | hole v =>
      obtain rfl := (show y = v from hy)
      have eq := leaf (θ := θ) (t := node g args) (by rw [same]; exact b) hx
      contradiction
    | node f ys =>
      have eq := (Tree.node.inj same).1
      subst f
      obtain ⟨i,mem⟩ := hx
      obtain ⟨j,next⟩ := hy
      have sameIndex : i = j := by have := unary g; omega
      subst j
      exact ih i mem next (congrFun (eq_of_heq (Tree.node.inj same).2) i)

theorem must_occur {p q : Pattern r X} {θ : X → Tree r} {x : X}
    (same : p.eval θ = q.eval θ) (fixed : ∀ ρ, p.eval ρ = q.eval ρ → ρ x = θ x)
    {u : Tree r} (diff : u ≠ θ x) : occurs x p ∨ occurs x q := by
  classical
  by_cases hp : occurs x p
  · exact .inl hp
  right
  apply Classical.byContradiction
  intro hq
  let ρ := fun y => if y = x then u else θ y
  have stays (t : Pattern r X) (no : ¬ occurs x t) : t.eval ρ = t.eval θ :=
    congr_eval _ (fun y hy => if_neg (show y ≠ x from fun he => no (he ▸ hy)))
  have eq := fixed ρ ((stays p hp).trans (same.trans (stays q hq).symm))
  exact diff (by simpa [ρ] using eq)

/-- One equation cannot force two different parameters to distinct
    constants, regardless of how many unary symbols are available. -/
theorem no_pair (unary : ∀ s, r s ≤ 1) {p q : Pattern r X} {θ : X → Tree r} {x y}
    (same : p.eval θ = q.eval θ) (a : Null (θ x)) (b : Null (θ y)) (diff : θ x ≠ θ y)
    (both : ∀ ρ, p.eval ρ = q.eval ρ → ρ x = θ x ∧ ρ y = θ y) : False := by
  have hx := must_occur same (fun ρ h => (both ρ h).1) (Ne.symm diff)
  have hy := must_occur same (fun ρ h => (both ρ h).2) diff
  rcases hx with l | r <;> rcases hy with u | v
  · exact diff (congrArg θ (unique unary l u))
  · exact diff (cancel unary l v a b same)
  · exact diff (cancel unary r u a b same.symm)
  · exact diff (congrArg θ (unique unary r v))

end JCA.Programs.Monadic
