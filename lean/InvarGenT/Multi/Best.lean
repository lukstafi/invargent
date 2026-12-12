import InvarGenT.Multi.Envelope
import InvarGenT.Multi.Controls

namespace InvarGenT.Lattice.Multi
namespace Task
variable {p : Order} (D : Task p) {r : Reading} {d : Direction}

theorem envelope_best (live : r.Live D.pre) (good : D.Good (D.envelope d)) :
    D.Best r d (D.compact d (D.envelope d)) := by
  refine ⟨D.compact_solution good d r,fun u other => ?_⟩
  have ok := D.tabulate_good false other.1 ((D.local_iff live _).mpr other.2)
  cases d with
  | low =>
    have bound := D.least_extension (f:=D.envelope .low) other.1
      (fun _ m hit => (D.low_bit m).mp hit _ ok)
    intro x mx
    apply always_le
    intro v bit
    rw [D.compact_eq] at bit
    exact bound _ mx v.atBit v.env bit
  | high =>
    have also := D.tabulate_good true other.1 ((D.local_iff live _).mpr other.2)
    have bound := D.greatest_extension (f:=D.envelope .high) other.1
      (fun _ m hit => (D.high_bit m).mpr ⟨_,also,hit⟩)
    intro x mx
    apply always_le
    intro v bit
    rw [D.compact_eq]
    exact bound _ mx v.atBit v.env bit

/-- One forced-bit test per reachable cell followed by a model check.
    Even when some solution exists, there may be no extremum. -/
def best (r : Reading) (d : Direction) : Option (Terms p) :=
  if D.initial r then
    let f := D.envelope d
    if (D.sparse.bad f).isNone then some (D.compact d f) else none
  else some (extreme p d)

theorem best_sound {t : Terms p} (yes : D.best r d = some t) : D.Best r d t := by
  rw [best] at yes
  split at yes
  · rename_i live
    dsimp only at yes
    split at yes
    · rename_i ok
      cases yes
      exact D.envelope_best ((D.initial_iff _).mp live) ((D.sparse_iff _).mp
        ((D.sparse.settled _).mp (Option.isNone_iff_eq_none.mp ok)))
    · contradiction
  · rename_i no
    cases yes
    refine ⟨⟨?_,D.vacuous (fun h => no ((D.initial_iff r).mpr h)) _⟩,fun u _ => ?_⟩
    · cases d <;> simp [Scoped,extreme,Tree.InScope,Tree.reads]
    · cases d
      · exact fun _ _ a _ => a.d.least _
      · exact fun _ _ a _ => a.d.greatest _

theorem best_iff (r : Reading) (d : Direction) :
    (D.best r d).isSome ↔ ∃ t, D.Best r d t := by
  constructor
  · intro hit
    obtain ⟨_,yes⟩ := Option.isSome_iff_exists.mp hit
    exact ⟨_,D.best_sound yes⟩
  · rintro ⟨t,ok⟩
    rw [best]
    split
    · rename_i live
      have model := D.best_envelope ((D.initial_iff _).mp live) ok
      have win := (D.sparse.settled _).mpr ((D.sparse_iff _).mpr model)
      simp [win]
    · rfl

/-- Uniqueness up to equality of denotations, including off-premise
    inputs. Inactive hidden names still count as outputs. -/
def Unique (r : Reading) := ∃ t, D.Best r .low t ∧ D.Best r .high t

def uniqueTest (r : Reading) : Bool :=
  match D.best r .low,D.best r .high with
  | some l,some h => D.hidden.all fun x => !refute [] ⟨h x,l x⟩
  | _,_ => false

private theorem below_iff (h l : Terms p) :
    (D.hidden.all fun x => !refute [] ⟨h x,l x⟩) ↔ D.Below h l := by
  simp only [List.all_eq_true,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,refute_iff]
  constructor
  · intro ok x m
    apply always_le
    intro v bit
    exact Classical.byContradiction fun no => ok x m
      ⟨v,by simp [Point.satisfies,Satisfies],fun holds => no (holds bit)⟩
  · rintro ok x m ⟨v,_,miss⟩
    exact miss (ok _ m v.atBit v.env)

theorem unique_iff (r : Reading) : D.uniqueTest r ↔ D.Unique r := by
  rw [uniqueTest]
  constructor
  · split
    · rename_i l h low high
      intro test
      have lo := D.best_sound low
      have hi := D.best_sound high
      have le := (D.below_iff h l).mp test
      exact ⟨l,lo,lo.1,fun _ ok x m =>
        AlwaysLe.trans (hi.2 _ ok x m) (le x m)⟩
    · intro h; contradiction
  · rintro ⟨t,min,max⟩
    obtain ⟨l,low⟩ := Option.isSome_iff_exists.mp ((D.best_iff r .low).mpr ⟨t,min⟩)
    obtain ⟨h,high⟩ := Option.isSome_iff_exists.mp ((D.best_iff r .high).mpr ⟨t,max⟩)
    rw [low,high]
    exact (D.below_iff _ _).mpr fun x m =>
      AlwaysLe.trans (max.2 h (D.best_sound high).1 x m)
        (min.2 l (D.best_sound low).1 x m)

end Task

namespace Controls

theorem no_extremum (r : Reading) : partition.best r .low = none := by
  cases eq : partition.best r .low with
  | none => rfl
  | some t =>
    have h := partition.best_sound eq
    exact (no_least r ⟨_,h.1,h.2⟩).elim

theorem one_split : (splitTask true).Unique .finiteJoins := by
  rw [← Task.unique_iff]
  decide

end Controls
end InvarGenT.Lattice.Multi
