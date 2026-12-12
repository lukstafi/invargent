import InvarGenT.Closure.Families
import InvarGenT.Retry

namespace InvarGenT.Closure.Example
open Runtime Formula Pat.Examples
open Runtime.Retry

def cargo (n : Int) := Ty.data 1 [] [n]

def load : Ctor where
  arity := 1
  Public := Int
  Hidden := Unit
  result := cargo
  datatype n := ⟨1,[],[n],rfl⟩
  guard _ _ := True
  field n _ _ := packet n

def packEntry : Entry where
  family := 0
  ctor := pack
  result n := ⟨[],[n],rfl⟩
  numeric := pack.guard
  weaken _ _ := id

def loadEntry : Entry where
  family := 1
  ctor := load
  result n := ⟨[],[n],rfl⟩
  numeric := load.guard
  weaken _ _ := id

def rules := [packEntry,loadEntry]
def lower (tag : Nat) : Bound := ⟨tag,none,some 0⟩
def pool := candidates 0 1 ++ candidates 1 1

/-- Decline the opposite bounds. For Load consult the previous round,
    never the result of the current Pack query. -/
def partialSolver (old : List Bound) (e : Entry) (b : Bound) :=
  if b = lower 0 ∧ e.family = 0 then Verdict.proved
  else if b = lower 1 ∧ e.family = 1 ∧ lower 0 ∈ old then .proved
  else .unknown

def S := search rules pool partialSolver
def inv := derived rules pool partialSolver

theorem actual_rounds : S.round 0 = [] ∧ S.round 1 = [lower 0] ∧
    S.round 2 = [lower 0,lower 1] ∧ S.solve = ([lower 0,lower 1],false) := by decide

theorem packet_iff (n : Int) : (lower 0).holds (packet n) ↔ 0 ≤ n := by
  simp [Bound.holds,Bound.atom,lower,packet,index]
  exact ⟨fun h => h _ Iff.rfl,fun h _ eq => eq.mp h⟩

theorem cargo_iff (n : Int) : (lower 1).holds (cargo n) ↔ 0 ≤ n := by
  simp [Bound.holds,Bound.atom,lower,cargo,index]
  exact ⟨fun h => h _ Iff.rfl,fun h _ eq => eq.mp h⟩

theorem justified : Admissible rules partialSolver := by
  intro old e mem b pass
  rcases List.mem_cons.mp mem with rfl | last
  · simp [partialSolver,packEntry] at pass
    subst b
    intro a h guard _
    apply (packet_iff _).mpr
    change a = h ∧ LE.le (α := Int) 0 h at guard
    rw [guard.1]; exact guard.2
  · obtain rfl := List.mem_singleton.mp last
    simp [partialSolver,loadEntry] at pass
    obtain ⟨rfl,prior⟩ := pass
    intro a _ _ fields
    apply (cargo_iff _).mpr
    exact (packet_iff _).mp (fields ⟨0,by decide⟩ _ prior)

theorem proved : ∀ old, ∀ e ∈ rules, ∀ b,
    partialSolver old e b = .proved → Accepted Valid (obligation old e b) := by
  intro old e mem b pass
  apply (ideal_iff _).mpr
  exact fun a h ⟨guard,fields⟩ => justified old e mem b pass a h guard fields

theorem enough (t : Ty) (h : inv t) : nonnegative t := by
  rintro n rfl
  have mem : lower 0 ∈ S.solve.1 := by decide
  exact (packet_iff n).mp (h _ mem)

theorem passes : Checked Valid inv Controls.empty program := by
  have all := checked_programs_are_typable valid_reliable Retry.checked
  cases all with
  | cons _ tail =>
    cases tail with
    | cons body _ =>
      exact ⟨Or.inl ((ideal_iff _).mpr trivial),
        Or.inr ((ideal_iff _).mpr ((Item.goal_iff ..).mpr (body.strengthen enough))),trivial⟩

theorem safe : ¬ Failure ext inv heap calls inside forward := by
  have cover : Covered heap (Declared rules) := by
    intro v k fields h
    exact ⟨packEntry,.head _,(coverage v k fields h).symm⟩
  have contract : Contract inv ext heap calls := by
    rintro x u v a b ⟨_,n,_,eq⟩ _ ⟨_,rfl⟩
    cases eq
    exact Has.close (.boolean true)
  have foreignOK : ∀ i ∈ program, Supplies inv ext heap foreign i := by
    intro i mem
    simp [program] at mem
    rcases mem with rfl | rfl
    · rintro t ⟨n,nn,rfl⟩
      exact Has.close (.primitive ⟨rfl,n,nn,rfl⟩)
    · trivial
  exact checked_with_search valid_reliable proved cover contract foreignOK
    (fun _ _ h => h.elim) passes focus path

end InvarGenT.Closure.Example

namespace InvarGenT.Closure.Example
open Runtime

def owed : Ctor where
  arity := 0
  Public := Unit
  Hidden := Unit
  result _ := cargo (-1)
  datatype _ := ⟨1,[],[-1],rfl⟩
  guard _ _ := True
  field _ _ := Fin.elim0

def owedEntry : Entry where
  family := 1
  ctor := owed
  result _ := ⟨[],[-1],rfl⟩
  numeric := owed.guard
  weaken _ _ := id

/-- The old table of responses incorrectly treats every Cargo
    constructor as Load. The additional query catches the error. -/
theorem rejects_stale : ¬ Admissible (owedEntry :: rules) partialSolver := by
  intro ok
  have bad := ok [lower 0] owedEntry (.head _) (lower 1) (by decide)
    () () trivial (fun i => nomatch i)
  exact (by decide : ¬ (0 : Int) ≤ -1) ((cargo_iff _).mp bad)

/-- With Owed declared, *every* reliable solver leaves this bound out. -/
theorem never_derives {solve : Solver} (trust : Admissible (owedEntry :: rules) solve) :
    lower 1 ∉ (search (owedEntry :: rules) pool solve).solve.1 := by
  let s := search (owedEntry :: rules) pool solve
  have checked := s.rounds _ _ (reliable _ trust _)
  have decl : Declared (owedEntry :: rules) owed := ⟨_,.head _,rfl⟩
  have rule : Rule (Declared (owedEntry :: rules)) (cargo (-1)) [] :=
    .block (k := owed) () () decl trivial
  have valid (k) : Facts Bound.holds (s.round k) (cargo (-1)) := by
    cases k with
    | zero => exact checked.initial _
    | succ k => exact checked.step k _ _ rule (fun _ mem => by cases mem)
  intro mem
  rw [Search.solved] at mem
  exact (by decide : ¬ (0 : Int) ≤ -1) ((cargo_iff _).mp (valid _ _ mem))

end InvarGenT.Closure.Example
