import JCA.Constants.Distinct
import JCA.Thesis.Budget

namespace JCA.Groups
open Thesis.Tuples
variable {V : Type} {n : Nat}

/-- A group has one principal port and these additional ports. The
    gap lets us charge all n auxiliary coordinates to any one group. -/
def width (i : Fin n) := n + 1 + (n+2)*i.val
abbrev Port (i : Fin n) := Fin (width i+1)

theorem wide (i : Fin n) : n < width i := by unfold width; omega

theorem spaced {i j : Fin n} (lt : j < i) : n + (width j+1) < width i := by
  have h := Nat.mul_le_mul_left (n+2) (show j.val+1 ≤ i.val from lt)
  rw [Nat.mul_succ] at h
  unfold width; omega

theorem onto_inj {f : Fin n → Fin n} (onto : ∀ i, ∃ j, f j = i)
    (i j) (eq : f i = f j) : i = j := by
  let xs := List.ofFn (fun x : Fin n => x)
  have mem (x) : x ∈ xs := List.mem_ofFn.mpr ⟨x,rfl⟩
  have nd : xs.Nodup := Constants.nodup_ofFn (fun _ _ h => h)
  have cover (y) (_ : y ∈ xs) : ∃ x ∈ xs, f x = y := by
    obtain ⟨x,h⟩ := onto y
    exact ⟨x,mem x,h⟩
  exact injective_at_bound nd cover (Nat.le_refl _) (mem i) (mem j) eq

/-- Every auxiliary leaf is available to every group. The other
    leaves are partitioned into output groups. All occurrences of
    a given marker group must come from its matching colour. -/
theorem matching (p : (i : Fin n) → Fin (width i) → V) (Z : Fin n → V)
    (Y : (i : Fin n) → Port i → V) (colour : Fin n → Nat)
    (distinct : ∀ i j k, p i j = p i k → j = k)
    (cover : ∀ i j, (∃ x, Z x = p i j) ∨ ∃ x u, Y x u = p i j)
    (reads : ∀ i j x u, Y x u = p i j → colour x = i.val+1) :
    ∀ i, colour i = i.val + 1 := by
  classical
  have outside (i) : ∃ j, ¬∃ x, Z x = p i j := by
    apply Classical.byContradiction
    intro no
    have le : (List.ofFn (p i)).length ≤ (List.ofFn Z).length := by
      apply length_bound (Constants.nodup_ofFn (distinct i))
      intro v hv
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hv
      exact List.mem_ofFn.mpr (Classical.byContradiction fun miss => no ⟨j,miss⟩)
    rw [List.length_ofFn,List.length_ofFn] at le
    exact Nat.not_le_of_lt (wide i) le
  have found (i : Fin n) : ∃ x, colour x = i.val+1 := by
    obtain ⟨j,m⟩ := outside i
    obtain ⟨x,u,h⟩ := (cover i j).resolve_left m
    exact ⟨x,reads _ _ _ _ h⟩
  let f (x : Fin n) : Fin n := ⟨min (colour x - 1) (n-1),by have := x.isLt; omega⟩
  have atColour (i x : Fin n) (h : colour x = i.val+1) : f x = i := by
    apply Fin.ext
    simp only [f,h]
    omega
  have onto (i) : ∃ x, f x = i := by
    obtain ⟨x,h⟩ := found i
    exact ⟨x,atColour i x h⟩
  have le (i x : Fin n) (h : colour x = i.val+1) : i ≤ x := by
    have bound : (List.ofFn (p i)).length ≤ (List.ofFn Z ++ List.ofFn (Y x)).length := by
      apply length_bound (Constants.nodup_ofFn (distinct i))
      intro v hv
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hv
      rw [List.mem_append,List.mem_ofFn,List.mem_ofFn]
      rcases cover i j with z|⟨y,u,m⟩
      · exact .inl z
      have hit := reads _ _ _ _ m
      have e := onto_inj onto y x ((atColour i y hit).trans (atColour i x h).symm)
      subst y
      exact .inr ⟨u,m⟩
    simp only [List.length_append,List.length_ofFn] at bound
    exact Nat.le_of_not_lt fun lt => Nat.not_le_of_lt (spaced lt) bound
  suffices ∀ k (i : Fin n), n ≤ i.val+k → colour i = i.val+1 from fun i => this n i (by omega)
  intro k
  induction k with
  | zero => intro i h; omega
  | succ k ih =>
    intro i h
    obtain ⟨x,hx⟩ := found i
    have := le i x hx
    by_cases eq : x = i
    · subst x; exact hx
    have := ih x (by omega)
    omega

end JCA.Groups
