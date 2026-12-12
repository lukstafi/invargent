import InvarGenT.Multi.Optimal
import InvarGenT.Multi.Optimize

namespace InvarGenT.Lattice.Multi

def Direction.bit : Direction → Bool
  | .low => true
  | .high => false

namespace Task
variable {p : Order} (D : Task p)

def form (d : Direction) (f : Table p) (x : Name) : Normal.Form p :=
  Normal.compress d.bit (D.visible x) (D.selected f x d.bit)

def compact (d : Direction) (f : Table p) : Terms p :=
  fun x => Normal.term d.bit (D.form d f x)

theorem compact_reduced (d : Direction) (f : Table p) : D.Reduced (D.compact d f) :=
  fun _ => Normal.in_scope (Normal.uses _ _ _) _

theorem compact_eq (d : Direction) (f : Table p) (x : Name) (v : Point p) :
    v.val (D.compact d f x) = v.val (D.reconstruct d f x) := by
  rw [Bool.eq_iff_iff]
  cases d with
  | low =>
    simp only [compact,form,Direction.bit,Normal.compress_iff,reconstruct,lower,Search.dnf_iff,
      Normal.positive]
  | high =>
    suffices eq : ¬ v.val (D.compact .high f x) ↔ ¬ v.val (D.upper f x) from by
      simpa only [Classical.not_not] using not_congr eq
    rw [upper,cnf_iff]
    apply Iff.trans (Bool.eq_false_iff (b:=v.val (D.compact .high f x))).symm
    simp only [compact,form,Direction.bit,Normal.compress_iff,Normal.negative]

/-- Equality is required only in accepted models, including infinite
    ones. The empty premise supplies the reduction to arbitrary points. -/
theorem compact_optimal {d : Direction} {f : Table p} {x : Name}
    {ys : Normal.Form p} (ok : Normal.Uses (D.visible x) ys) (r : Reading)
    (eq : ∀ a : Model p, r.accepts a → ∀ ρ,
      (D.reconstruct d f x).eval a ρ = (Normal.term d.bit ys).eval a ρ) :
    (D.form d f x).length ≤ ys.length ∧ Normal.literals (D.form d f x) ≤ Normal.literals ys := by
  apply Normal.optimal ok
  intro v
  change v.val (D.compact d f x) = _
  rw [D.compact_eq]
  have pre : v.satisfies [] := by simp [Point.satisfies,Satisfies]
  apply Bool.eq_iff_iff.mpr
  constructor
  · apply (Reading.reduction r.live_nil ⟨D.reconstruct d f x,Normal.term d.bit ys⟩).mp _ v pre
    intro a ha ρ _
    simp only [Edge.holds,eq a ha ρ]
    exact a.d.refl _
  · apply (Reading.reduction r.live_nil ⟨Normal.term d.bit ys,D.reconstruct d f x⟩).mp _ v pre
    intro a ha ρ _
    simp only [Edge.holds,eq a ha ρ]
    exact a.d.refl _

theorem compact_solution {f : Table p} (h : D.Good f) (d : Direction) (r : Reading) :
    D.Solution r (D.compact d f) := by
  have sc := D.compact_reduced d f
  refine ⟨D.reduced_scoped sc,?_⟩
  by_cases live : r.Live D.pre
  · apply (D.local_iff live _).mp
    have hit : D.Realizes (D.compact d f) f := by
      intro x hx v mv
      rw [compact_eq]
      cases d with
      | low => exact D.lower_realizes h.1 x hx v mv
      | high => exact D.upper_realizes h.1 x hx v mv
    exact (D.realizes_iff sc hit).mp h.2
  · exact D.vacuous live _

/-- Search direction and output normal form can be chosen separately. -/
def chooseTable (budget : Nat) :=
  if D.horn .low then D.search .low
  else if D.horn .high then D.search .high
  else match D.plan budget with
    | some q => D.byPlan q
    | none => D.search .low

theorem chosen {budget : Nat} {f : Table p} (yes : D.chooseTable budget = some f) :
    D.Good f := by
  unfold chooseTable at yes
  split at yes
  · exact D.found yes
  split at yes
  · exact D.found yes
  split at yes
  · exact D.byPlan_sound yes
  · exact D.found yes

theorem chooseTable_iff (budget : Nat) :
    (D.chooseTable budget).isSome ↔ ∃ f, D.Good f := by
  unfold chooseTable
  split
  · exact D.search_iff _
  split
  · exact D.search_iff _
  split
  · exact D.byPlan_iff _
  · exact D.search_iff _

def extract (r : Reading) (budget : Nat) (d : Direction) : Option (Terms p) :=
  if D.live r then D.compact d <$> D.chooseTable budget else some (extreme p d)

theorem extract_sound {r : Reading} {budget : Nat} {d : Direction} {t : Terms p}
    (yes : D.extract r budget d = some t) : D.Solution r t := by
  rw [extract] at yes
  split at yes
  · obtain ⟨_,ok,rfl⟩ := Option.map_eq_some.mp yes
    exact D.compact_solution (D.chosen ok) d r
  · rename_i no
    cases yes
    refine ⟨?_,D.vacuous (fun h => no ((D.live_iff r).mpr h)) _⟩
    cases d <;> simp [Scoped,extreme,Tree.InScope,Tree.reads]

theorem extract_iff (r : Reading) (budget : Nat) (d : Direction) :
    (D.extract r budget d).isSome ↔ D.Solvable r := by
  rw [extract,table_iff]
  split
  · rename_i yes
    rw [Option.isSome_map,chooseTable_iff,or_iff_right (fun no => no ((D.live_iff r).mp yes))]
  · rename_i no
    exact iff_of_true rfl (.inl fun h => no ((D.live_iff r).mpr h))

def render (gen : Fin p.k → String) : Tree p → String
  | .top => "⊤"
  | .bot => "⊥"
  | .name x => s!"v{x}"
  | .gen i => gen i
  | .meet l r => s!"({render gen l} ⊓ {render gen r})"
  | .join l r => s!"({render gen l} ⊔ {render gen r})"

def report (r : Reading) (budget : Nat) (d : Direction)
    (gen : Fin p.k → String := fun i => s!"g{i.val}") :=
  (D.extract r budget d).map fun t => (D.bindings t).map fun (x,u) => (x,render gen u)

end Task
end InvarGenT.Lattice.Multi
