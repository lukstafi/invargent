import InvarGenT.Multi.DirectCorrect
import InvarGenT.Multi.Controls

namespace InvarGenT.Lattice.Multi.DirectExamples
open Controls

/-- A cyclic conjunction with an external input. The first binding
    learns its lower bound in round one, the others in rounds two and
    three. The opposite direction propagates around the cycle too. -/
def cycle : Task plain :=
  ⟨[],[⟨.name 3,.name 0⟩,⟨.name 0,.name 1⟩,⟨.name 1,.name 2⟩,
    ⟨.name 2,.name 0⟩,⟨.name 2,.name 3⟩], [0,1,2],fun _ => [3]⟩

theorem cyclic : cycle.Pure .low ∧ cycle.Pure .high ∧
    cycle.validate .finiteJoins (cycle.direct .low) ∧ cycle.validate .pairs (cycle.direct .high) ∧
    cycle.validate .finiteJoins (cycle.rounds .low 2) = false := by decide

/-- A smaller scope rules out blind inlining. Requiring 0 ≤ 1 still
    admits the two constant witnesses. -/
def indirect : Task plain := ⟨[],[⟨.name 0,.name 1⟩],[0,1],fun x => if x = 0 then [2] else []⟩

theorem fallback : ¬ indirect.Pure .low ∧ indirect.Solvable .finiteJoins := by
  rw [← Task.synthesize_iff _ _ .low]
  decide

/-- The bound n on the number of synchronous rounds is attained for
    every n, even with no public names. -/
def link (i : Nat) : Edge plain :=
  ⟨if i = 0 then .top else .name (i-1),.name i⟩

def line (n : Nat) : Task plain :=
  ⟨[],(List.range n).map link,List.range n,fun _ => []⟩

theorem pure_line (n : Nat) : (line n).Pure .low := by
  intro e m
  obtain ⟨i,mi,rfl⟩ := List.mem_map.mp m
  refine .inr ⟨i,mi,rfl,?_⟩
  have lt := List.mem_range.mp mi
  by_cases h : i = 0
  · simp [Task.Fits,Direction.body,link,h,Tree.reads]
  · have less : i-1 < n := by omega
    simp [Task.Fits,Direction.body,link,h,Tree.reads,line,less,Task.available]

theorem reaches (v : Point plain) {n : Nat} (steps : Nat) {i : Nat} (hi : i < n) :
    v.val ((line n).rounds .low steps i) ↔ i < steps := by
  induction steps generalizing i with
  | zero =>
    simp [Task.rounds,Task.extreme,Point.val,Tree.eval,Point.atBit,boolDL]
  | succ steps ih =>
    rw [Task.rounds]
    change v.val _ = Direction.low.bit ↔ _
    rw [Task.advance_iff]
    constructor
    · rintro (old | ⟨_,e,m,eq,yes⟩)
      · exact Nat.lt_succ_of_lt ((ih hi).mp old)
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp m
      change Tree.name j = Tree.name i at eq
      cases eq
      by_cases h : i = 0
      · omega
      have earlier : i-1 < n := by omega
      have hit : v.val ((line n).rounds .low steps (i-1)) := by
        change (Task.fill _ _ _).val (if i = 0 then .top else .name (i-1)) = true at yes
        rw [if_neg h] at yes
        have prev : i-1 ∈ (line n).hidden := List.mem_range.mpr earlier
        simpa only [Task.fill,Task.write,Point.val,Tree.eval,if_pos prev] using yes
      have := (ih earlier).mp hit
      omega
    · intro lt
      have mem : i ∈ List.range n := List.mem_range.mpr hi
      refine .inr ⟨mem,link i,List.mem_map.mpr ⟨i,mem,rfl⟩,rfl,?_⟩
      by_cases h : i = 0
      · rw [Direction.body,link]
        simp [h,Point.val,Tree.eval,Point.atBit,boolDL,Direction.bit]
      have earlier : i-1 < n := by omega
      have hit := (ih earlier).mpr (by omega)
      have prev : i-1 ∈ (line n).hidden := List.mem_range.mpr earlier
      simpa only [Direction.body,link,if_neg h,Task.fill,Task.write,Point.val,Tree.eval,
        if_pos prev,Direction.bit] using hit

theorem sharp (r : Reading) {n steps : Nat} (short : steps < n) :
    ¬ (line n).validate r ((line n).rounds .low steps) := by
  intro ok
  let D := line n
  let t := D.rounds .low steps
  let v : Point plain := ⟨plain.empty,fun _ => true⟩
  have works := (D.validate_iff _ _).mp ok
  have good := (D.local_iff r.live_nil _).mpr works v
    (by simp [D,line,Point.satisfies,Satisfies])
  have need := D.round_bound .low (v:=v) (t:=t) good n steps
  have bit : v.val (t steps) :=
    (show v.val (D.rounds .low n steps) → v.val (t steps) from
      by simpa only [Task.pattern,beq_iff_eq,Direction.bit] using need)
      ((reaches v n short).mpr short)
  exact Nat.lt_irrefl _ ((reaches v steps short).mp bit)

end InvarGenT.Lattice.Multi.DirectExamples
