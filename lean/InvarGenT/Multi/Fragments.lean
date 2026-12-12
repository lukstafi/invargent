import InvarGenT.Multi.Extrema

namespace InvarGenT.Lattice.Multi.Task
variable {p : Order} (D : Task p)

/-- Number of simultaneous alternatives that can face the search at a
    single comparison. Only hidden leaves count. In the high direction
    the search dualizes both lattice operations and reverses comparisons. -/
def width (d : Direction) : Tree p → Nat
  | .name x => if x ∈ D.hidden then 1 else 0
  | .gen _ | .top | .bot => 0
  | .meet l r => match d with
    | .low => max (width d l) (width d r)
    | .high => width d l + width d r
  | .join l r => match d with
    | .low => width d l + width d r
    | .high => max (width d l) (width d r)

def horn : Direction → Bool
  | .low => D.goals.all fun e => decide (D.width .low e.right ≤ 1)
  | .high => D.goals.all fun e => decide (D.width .high e.left ≤ 1)

theorem width_low (v : Point p) (t : Tree p) :
    (D.translate v t).width = D.width .low t := by
  induction t with
  | name x => by_cases h : x ∈ D.hidden <;> simp [width,translate,Circuit.width,h]
  | join | meet => simp_all [width,translate,Circuit.width]
  | _ => rfl

theorem width_high (v : Point p) (t : Tree p) :
    (D.translate v t).dual.width = D.width .high t := by
  induction t with
  | name x => by_cases h : x ∈ D.hidden <;> simp [width,translate,Circuit.dual,Circuit.width,h]
  | join | meet => simp_all [width,translate,Circuit.dual,Circuit.width]
  | _ => rfl

theorem horn_low (ok : D.horn .low) : D.system.horn := by
  rw [horn,List.all_eq_true] at ok
  apply List.all_eq_true.mpr
  intro r m
  rcases List.mem_append.mp m with order | goal
  · obtain ⟨_,_,_,_,_,_,rfl⟩ := (mem_links ..).mp order
    exact decide_eq_true (Nat.le_refl _)
  · obtain ⟨v,_,goal⟩ := List.mem_flatMap.mp goal
    obtain ⟨e,me,rfl⟩ := List.mem_map.mp goal
    simpa only [requirement,width_low] using ok e me

theorem horn_high (ok : D.horn .high) : D.system.dual.horn := by
  rw [horn,List.all_eq_true] at ok
  apply List.all_eq_true.mpr
  intro r m
  obtain ⟨_,orig,rfl⟩ := List.mem_map.mp m
  rcases List.mem_append.mp orig with order | goal
  · obtain ⟨_,_,_,_,_,_,rfl⟩ := (mem_links ..).mp order
    exact decide_eq_true (Nat.le_refl _)
  · obtain ⟨v,_,goal⟩ := List.mem_flatMap.mp goal
    obtain ⟨e,me,rfl⟩ := List.mem_map.mp goal
    simpa only [Rule.dual,requirement,width_high] using ok e me

theorem least_iff {r : Reading} (h : D.horn .low) :
    D.Solvable r ↔ ∃ t, D.synthesize r .low = some t ∧ D.Solution r t ∧
      ∀ u, D.Solution r u → D.Below t u := by
  constructor
  · intro yes
    obtain ⟨t,ok⟩ := Option.isSome_iff_exists.mp ((D.synthesize_iff r .low).mpr yes)
    exact ⟨t,ok,D.sound ok,fun _ => D.least (System.deterministic (D.horn_low h)) ok⟩
  · rintro ⟨t,_,sol,_⟩
    exact ⟨t,sol⟩

theorem greatest_iff {r : Reading} (h : D.horn .high) :
    D.Solvable r ↔ ∃ t, D.synthesize r .high = some t ∧ D.Solution r t ∧
      ∀ u, D.Solution r u → D.Below u t := by
  constructor
  · intro yes
    obtain ⟨t,ok⟩ := Option.isSome_iff_exists.mp ((D.synthesize_iff r .high).mpr yes)
    exact ⟨t,ok,D.sound ok,fun _ => D.greatest (System.deterministic (D.horn_high h)) ok⟩
  · rintro ⟨t,_,sol,_⟩
    exact ⟨t,sol⟩

end InvarGenT.Lattice.Multi.Task
