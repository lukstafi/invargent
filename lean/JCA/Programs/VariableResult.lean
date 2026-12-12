import JCA.Programs.Correspondence

namespace JCA.Programs.VariableResult
open Pattern Program

def r : Unit → Nat := fun _ => 0

def names : Roster (Option Bool) :=
  ⟨[none,some false,some true],by rintro (_|(_|_)) <;> simp,by simp⟩

/-- The rows require x = y and x = z respectively. -/
def D (i : Bool) : Constraint r (Option Bool) := [⟨hole none,hole (some i)⟩]
def C (_ : Bool) : Constraint r (Option Bool) := []

theorem feasible : Feasible D C :=
  fun _ => ⟨fun _ => .node () (fun j => nomatch j),by simp [D,Holds,eval],by simp [C,Holds]⟩

noncomputable abbrev P := (prepare names feasible).program
noncomputable abbrev A := (prepare names feasible).compiles

noncomputable def scheme : Option Bool → P.Term Unit
  | none => hole ()
  | some _ => P.result

theorem when_opens (θ : Unit → P.Ty) (i : Bool) :
    Holds (P.embed D i) (fun x => (scheme x).eval θ) ↔ θ () = P.R := by
  have var (x : Option Bool) : P.extend.term (hole x) = hole x := rfl
  simp [embed,D,Branching.Frames.translate,Branching.Frames.eqn,Holds,var,scheme,eval]

/-- The fit and body constraints admit T(p,R,R) → p. -/
theorem solution : P.Solution (A.install scheme (hole ())) := by
  apply A.accepted_with
  · intro i
    constructor
    · exact ⟨_,⟨fun _ => P.R,fun _ => rfl⟩,(when_opens _ i).mpr rfl⟩
    · intro _ _ _ _ h; cases h
  · exact fun θ i => (when_opens θ i).mp

theorem live (symbols : Roster Unit) (Γ : InvarGenT.Env) (inv : InvarGenT.Invariant) :
    Core.LiveType P symbols Γ inv (P.tag scheme) (hole ()) :=
  (Core.realize_live symbols A Γ inv scheme _).mpr solution

/-- Some instances of this very same solution return a type other
    than R. The result can be any ground type. -/
theorem unrestricted (t : P.Ty) :
    ∃ s, P.Pair (A.install scheme (hole ())) s t :=
  ⟨_,(A.pair_iff scheme (hole ()) _ _).mpr ⟨fun _ => t,rfl,rfl⟩⟩

theorem varies : ∃ s t, P.Pair (A.install scheme (hole ())) s t ∧ t ≠ P.R := by
  obtain ⟨s,h⟩ := unrestricted (P.arrow P.R P.R)
  exact ⟨s,_,h,fun eq => by cases (Tree.node.inj eq).1⟩

end JCA.Programs.VariableResult
