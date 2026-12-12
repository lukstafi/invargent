import JCA.Words.Correspondence
import JCA.Words.Infinite
import JCA.Words.Guard

namespace JCA.Words.Controls

def rank (s : Bool) := if s then 1 else 0
def sig : Signature rank := ⟨false,rfl,⟨true,rfl⟩⟩
theorem mono (s) : rank s ≤ 1 := by cases s <;> decide

def unitClause (b : Bool) : ThreeSAT.Clause Unit := (((),b),((),b),((),b))

theorem accepts :
    let b := compile (ThreeSAT.encode sig.g [unitClause true])
    HasAnswer (Single.D b sig) (Single.C b sig) := by
  apply (Single.three_sat sig mono _).mpr
  exact ⟨fun _ => true,by simp [ThreeSAT.SatAt,ThreeSAT.TrueAt,unitClause]⟩

theorem rejects :
    let b := compile (ThreeSAT.encode sig.g [unitClause true,unitClause false])
    ¬HasAnswer (Single.D b sig) (Single.C b sig) := by
  intro b ans
  obtain ⟨v,ok⟩ := (Single.three_sat sig mono _).mp ans
  cases h : v () <;> simp [ThreeSAT.SatAt,ThreeSAT.TrueAt,unitClause,h] at ok

def cycle (a : A) : System A Unit := [([.inr ()],[.inl a,.inr ()])]

theorem fixed_point :
    ¬HasAnswer ((compile (cycle sig.g)).D sig) ((compile (cycle sig.g)).C sig) := by
  rw [reduction sig mono]
  rintro ⟨σ,h⟩
  have len := congrArg List.length (h _ (.head _))
  simp [cycle] at len

/-- One true switch activates the impossible equation a = ε. -/
def bad : Guard Bool Unit Unit := ⟨((),true),[.inl true],[]⟩

theorem enabled :
    ¬Solvable (number (guardSystem true false [[((),true)]] [bad] [])) := by
  rw [numbered_guard_iff _ _ (by decide)]
  rintro ⟨σ,v,h⟩
  cases e : v () <;> simp [Guarded,Allowed,Guard.Holds,bad,e] at h

theorem disabled :
    Solvable (number (guardSystem true false [[((),false)]] [bad] [])) := by
  rw [numbered_guard_iff _ _ (by decide)]
  exact ⟨fun _ => [],fun _ => false,by simp [Guarded,Allowed,Guard.Holds,bad,Satisfies]⟩

/-- If the two chosen letters coincide, a nonempty remainder can
    commute with both switch words. -/
theorem coincident :
    Solvable (guardSystem true true [[((),true)]] [bad] []) := by
  let τ : GuardVar Bool Unit Unit → List Bool := fun
    | .bit (_,true) | .flip (_,true) => [true,true]
    | .rest _ false => [true]
    | _ => []
  refine ⟨τ,?_⟩
  simp [Satisfies,guardSystem,Switch.clause,Switch.row,Switch.check,Switch.part,
    Switch.plain,Switch.lift,τ,bad]

/-- A ground witness common to both rows would have to set h to a
    and g(z) at once. -/
theorem separate (R : Relation rank Infinite.Coordinate)
    (ok : Answers (Infinite.D sig) (Infinite.C sig) R) :
    ¬∃ v, R v ∧ ∀ b, Holds (Infinite.D sig b) v := by
  rintro ⟨v,h,both⟩
  have first := both false
  have second := (ok true).2 _ h (both true)
  simp [Holds,Infinite.D,Infinite.C,Pattern.eval] at first second
  exact sig.diff (Tree.node.inj (second.symm.trans first)).1

end JCA.Words.Controls
