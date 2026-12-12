import InvarGenT.Progress.Family

namespace InvarGenT.Progress.Screen
open Indexed Linear.Presburger

def query {n : Nat} (ps : List Atom) (rows : Fin n → Option Row) : Req :=
  .counter ⟨[],[],goal ps rows⟩

def seek {n : Nat} (ps : List Atom) (rows : Fin n → Option Row) :=
  (search (query ps rows)).join

theorem seek_ok {n : Nat} {ps : List Atom} {rows : Fin n → Option Row} {ρ}
    (eq : seek ps rows = some ρ) :
    allHold ρ ps ∧ ¬ ∃ i row, rows i = some row ∧ trueRow ρ row := by
  obtain ⟨_,counter⟩ := search_matches (r := query ps rows) (Option.join_eq_some.mp eq)
  exact Classical.not_imp.mp (mt (goal_iff ..).mpr counter)

theorem no_counter {n : Nat} {ps : List Atom} {rows : Fin n → Option Row}
    (linear : supported (goal ps rows)) (noneFound : seek ps rows = none) :
    Screen.verify ps rows := by
  have supported' : supported (body (query ps rows)) := linear
  apply (verify_iff linear).mpr
  intro ρ pre
  apply Classical.byContradiction
  intro miss
  have sat : (query ps rows).Sat := by
    apply (sat_iff _).mpr
    refine ⟨ρ,?_,fun good => miss ((goal_iff ..).mp good pre)⟩
    simp [allHold]
  have found := (correct supported').1.mpr sat
  unfold seek at noneFound
  unfold solve at found
  split at found
  · rename_i σ h
    rw [h] at noneFound
    contradiction
  all_goals contradiction

namespace Cases
variable (c : Cases) (ds : List Decl) (labels : List Nat) (tag : Nat)

def attempt (d : Decl) : Option (Decl × Val) :=
  if d.tag = tag then (seek (premise labels d) (c.rows (.block d))).map (d,·)
  else none

/-- The first declaration with a failing valuation. This may still be
    a spurious warning when the observation bounds are conservative. -/
def counter := ds.findSome? (c.attempt labels tag)

variable {c ds labels tag}

theorem counter_spec {d ρ} (eq : c.counter ds labels tag = some (d,ρ)) :
    d ∈ ds ∧ d.tag = tag ∧ allHold ρ (premise labels d) ∧
      ¬ ∃ i row, c.rows (.block d) i = some row ∧ trueRow ρ row := by
  obtain ⟨l,a,r,rfl,hit,_⟩ := List.findSome?_eq_some_iff.mp eq
  rw [attempt] at hit
  split at hit
  · rename_i tagged
    obtain ⟨_,found,pair⟩ := Option.map_eq_some.mp hit
    cases pair
    exact ⟨List.mem_append_right _ (.head _),tagged,seek_ok found⟩
  · contradiction

theorem counter_iff
    (linear : ∀ d ∈ ds, d.tag = tag → supported (goal (premise labels d) (c.rows (.block d)))) :
    c.counter ds labels tag = none ↔ c.family ds labels tag := by
  constructor
  · intro noneFound
    apply List.all_eq_true.mpr
    intro d m
    by_cases hit : d.tag = tag
    · have no := List.findSome?_eq_none_iff.mp noneFound d m
      simp only [attempt,hit,if_true,Option.map_eq_none'] at no
      exact (Bool.or_eq_true ..).mpr (.inr (no_counter (linear d m hit) no))
    · simp [hit]
  · intro ok
    cases eq : c.counter ds labels tag with
    | none => rfl
    | some val =>
      obtain ⟨d,ρ⟩ := val
      obtain ⟨m,hit,pre,bad⟩ := counter_spec eq
      have yes := ((Bool.or_eq_true ..).mp (List.all_eq_true.mp ok d m)).resolve_left
        (by simp [hit])
      exact (bad (verified yes ρ pre)).elim

end Cases
end InvarGenT.Progress.Screen
