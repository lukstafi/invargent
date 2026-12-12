import InvarGenT.Invariants.Controls

/- A scheme may mention a free witness only in its guard. At each fixed
   n, the invariant of Packet n is independent of that choice. The set
   of n admitted by the scheme can still depend on it. -/
namespace InvarGenT.Invariants.Examples
open Formula Runtime Runtime.Retry

def guarded (g : List Test) : Spec := ⟨[.num 1], g, .arr (pkt 1) .bool⟩

def guardBlock (g : List Test) := Block.bind 2 (guarded g) bad done

def admitted (g : List Test) (w u : Val) :=
  (guarded g).admits (Scope.empty.enter (guarded g) (valuation 0) w u)

def confined (g : List Test) (w : Val) :=
  (∃ u, admitted g w u) ∧ ∀ u, admitted g w u → num u 1 < 0

/-- The inhabitance check forces an instance of the scheme. Nothing
    here requires a value in the domain of that instance. -/
theorem guardBlock_iff (gate : Gate) (g : List Test) :
    accepts gate (guardBlock g) ↔
      gate Scope.empty (guarded g) = true ∧ ∃ w, confined g w := by
  rw [accepts, ideal_iff, guardBlock, Block.holds_bind]
  constructor
  · rintro ⟨_, w, proof, ⟨u, live⟩, _⟩
    refine ⟨((bad_iff ..).mp (proof u live)).1, w, ⟨u,live⟩, ?_⟩
    intro z hz
    exact ((bad_iff ..).mp (proof z hz)).2
  · rintro ⟨ok, w, live, all⟩
    refine ⟨bad_value, w, ?_, live, done_ok rfl⟩
    intro u hu
    exact (bad_iff ..).mpr ⟨ok, all u hu⟩

def eq (x : Nat) (rhs : Index) := Test.equal (.int (.var x)) (.int rhs)
def correlated := [eq 1 (.var 0)]
def fixed (n : Int) := [eq 1 (.const n)]
def constrained (n : Int) := correlated ++ [eq 0 (.const n)]

theorem admitted_correlated (w u : Val) :
    admitted correlated w u ↔ num u 1 = num w 0 := by
  simp [admitted, Spec.admits, guarded, correlated, eq, Test.holds, Annotation.eval, Index.eval]
  rfl

theorem admitted_fixed (n : Int) (w u : Val) :
    admitted (fixed n) w u ↔ num u 1 = n := by
  simp [admitted, Spec.admits, guarded, fixed, eq, Test.holds, Annotation.eval, Index.eval]
  rfl

theorem admitted_constrained (n : Int) (w u : Val) :
    admitted (constrained n) w u ↔ num u 1 = num w 0 ∧ num w 0 = n := by
  simp [admitted, Spec.admits, guarded, constrained, correlated, eq, Test.holds,
    Annotation.eval, Index.eval]
  rfl

theorem confined_correlated (w : Val) : confined correlated w ↔ num w 0 < 0 := by
  simp only [confined, admitted_correlated]
  constructor
  · rintro ⟨⟨u,h⟩,all⟩
    rw [← h]
    exact all u h
  · intro neg
    exact ⟨⟨valuation (num w 0), rfl⟩, fun u h => h.symm ▸ neg⟩

theorem fixed_iff (n : Int) : accepts Scope.allow (guardBlock (fixed n)) ↔ n < 0 := by
  rw [guardBlock_iff]
  simp only [confined, admitted_fixed]
  constructor
  · rintro ⟨_,w,⟨u,h⟩,all⟩
    rw [← h]
    exact all u h
  · intro neg
    exact ⟨rfl, valuation 0, ⟨valuation n,rfl⟩, fun u h => h.symm ▸ neg⟩

theorem constrained_iff (n : Int) :
    accepts Scope.allow (guardBlock (constrained n)) ↔ n < 0 := by
  rw [guardBlock_iff]
  simp only [confined, admitted_constrained]
  constructor
  · rintro ⟨_,w,⟨u,h⟩,all⟩
    rw [← h.2, ← h.1]
    exact all u h
  · intro neg
    exact ⟨rfl, valuation n, ⟨valuation n,rfl,rfl⟩, fun u h => (h.1.trans h.2).symm ▸ neg⟩

theorem guard_control :
    ¬ accepts Scope.allow (guardBlock []) ∧
    accepts Scope.allow (guardBlock correlated) ∧
    ¬ accepts Scope.guardAware (guardBlock correlated) ∧
    accepts Scope.allow (guardBlock (fixed (-1))) ∧
    ¬ accepts Scope.allow (guardBlock (fixed 2)) ∧
    ¬ accepts Scope.allow (guardBlock (constrained 2)) := by
  rw [fixed_iff, fixed_iff, constrained_iff, guardBlock_iff, guardBlock_iff, guardBlock_iff]
  refine ⟨?_, ⟨rfl, valuation (-1), (confined_correlated _).mpr (by decide)⟩, ?_,
    by decide, by decide, by decide⟩
  · rintro ⟨_, w, _, all⟩
    have impossible := all (valuation 2) (by simp [admitted, Spec.admits, guarded])
    exact (by decide : ¬ num (valuation 2) 1 < 0) impossible
  · rintro ⟨ok,_⟩
    contradiction

/-- The packet in the retry example supplies a real argument when k = 2.
    When k is negative, no heap covered by that signature can supply one. -/
theorem packet_two : Has (facts 1) ext heap .box (packet 2) := by
  apply Has.close
  exact .block (k := Pat.Examples.pack) (fields := fun _ => Addr.two)
    (2 : Int) (2 : Int) ⟨rfl, by decide⟩ (fun _ => Has.close (.integer 2))

def Live (w : Val) {V : Type} (heap : Heap V) (ext : External) :=
  ∃ u v, admitted correlated w u ∧ Has (facts 1) ext heap v (packet (num u 1))

theorem can_hide :
    Scope.empty.allow (guarded correlated) = true ∧
    Live (valuation 2) heap ext ∧
    ∃ w, confined correlated w ∧ ∀ {V : Type} (heap : Heap V) (ext : External),
      Covered heap signature → ¬ Live w heap ext := by
  have conf : confined correlated (valuation (-1)) := (confined_correlated _).mpr (by decide)
  refine ⟨rfl, ⟨valuation 2, .box, (admitted_correlated ..).mpr rfl, packet_two⟩,
    valuation (-1), conf, ?_⟩
  rintro V store ext covered ⟨u, v, admitted, value⟩
  exact (Int.not_le.mpr (conf.2 _ admitted)) (accurate_round covered rounds 1 _ _ value _ rfl)

end InvarGenT.Invariants.Examples
