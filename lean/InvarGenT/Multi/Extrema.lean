import InvarGenT.Multi.Synthesize

namespace InvarGenT.Lattice.Multi
variable {p : Order}

/-- Compare the terms everywhere, even in environments that fail the
    premise. The lattice need not meet either set of generator exclusions. -/
def AlwaysLe (l r : Tree p) :=
  ∀ a : Model p, ∀ ρ, a.d.le (l.eval a ρ) (r.eval a ρ)

theorem always_le {l r : Tree p} (h : ∀ v : Point p, v.val l → v.val r) :
    AlwaysLe l r := by
  intro a ρ
  apply Classical.byContradiction
  intro no
  obtain ⟨v,_,miss⟩ := a.distinguish (es := []) ρ (by simp [Satisfies]) ⟨l,r⟩ no
  exact miss (h v)

namespace Task
variable (D : Task p) {t u : Terms p} {f : Table p} {r : Reading}

def Below (t u : Terms p) := ∀ x ∈ D.hidden, AlwaysLe (t x) (u x)

/-- Fix the irrelevant names to bottom when comparing against an
    arbitrary witness. Their values at the point being tested can only
    make the competing term larger. -/
theorem least_extension (sc : D.Scoped t)
    (le : ∀ a ∈ D.cells, f a → D.tabulate false t a) :
    D.Below (D.lower f) t := by
  intro x hx
  apply always_le
  intro v yes
  obtain ⟨active,u,mu,bit,up⟩ := (D.lower_iff ..).mp yes
  have hit := le _ (D.reachable active mu) bit
  rw [D.tabulate_at sc hx] at hit
  have high : Point.Above (D.available x) (D.restrict u false) v := by
    refine ⟨up.1,fun y my h => ?_⟩
    by_cases used : y ∈ D.inputs
    · exact up.2 _ ((D.mem_visible ..).mpr ⟨my,used⟩)
        (by simpa [restrict,used] using h)
    · simp [restrict,used] at h
  exact Point.up high (sc x hx) hit

theorem greatest_extension (sc : D.Scoped t)
    (le : ∀ a ∈ D.cells, D.tabulate true t a → f a) :
    D.Below t (D.upper f) := by
  intro x hx
  apply always_le
  intro v yes
  apply Classical.byContradiction
  intro no
  obtain ⟨active,u,mu,bit,up⟩ := (D.upper_iff ..).mp no
  have high : Point.Above (D.available x) v (D.restrict u true) := by
    refine ⟨up.1,fun y my h => ?_⟩
    by_cases used : y ∈ D.inputs
    · simpa [restrict,used] using up.2 _ ((D.mem_visible ..).mpr ⟨my,used⟩) h
    · simp [restrict,used]
  apply Bool.eq_false_iff.mp bit
  apply le _ (D.reachable active mu)
  rw [D.tabulate_at sc hx]
  exact Point.up high (sc x hx) yes

theorem least (h : D.system.Deterministic) (ok : D.synthesize r .low = some t)
    (other : D.Solution r u) : D.Below t u := by
  by_cases live : r.Live D.pre
  · obtain ⟨_,yes,rfl⟩ := D.realized live ok
    have model := D.tabulate_good false other.1 ((D.local_iff live _).mpr other.2)
    exact D.least_extension other.1 fun a _ =>
      System.least h yes ((D.system_iff _).mpr model) a
  · rw [synthesize,if_neg (fun e => live ((D.live_iff r).mp e))] at ok
    cases ok
    exact fun _ _ a _ => a.d.least _

theorem greatest (h : D.system.dual.Deterministic) (ok : D.synthesize r .high = some t)
    (other : D.Solution r u) : D.Below u t := by
  by_cases live : r.Live D.pre
  · obtain ⟨_,yes,rfl⟩ := D.realized live ok
    have model := D.tabulate_good true other.1 ((D.local_iff live _).mpr other.2)
    exact D.greatest_extension other.1 fun a _ =>
      System.greatest h yes ((D.system_iff _).mpr model) a
  · rw [synthesize,if_neg (fun e => live ((D.live_iff r).mp e))] at ok
    cases ok
    exact fun _ _ a _ => a.d.greatest _

end Task
end InvarGenT.Lattice.Multi
