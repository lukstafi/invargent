import InvarGenT.Linear.Solver
import InvarGenT.Linear.Alternatives

namespace InvarGenT.Linear
open Indexed Symbolic

/-- Keep a single premise path fixed when testing a conjunction.
    The constructor for implication must handle every possible path. -/
def branches (rs : Rows) : Indexed.F → Bool
  | .top => true
  | .atom a => Alternative.check rs a
  | .and p q => branches rs p && branches rs q
  | .imp ps q => (Alternative.paths ps).all (fun ss => branches (ss ++ rs) q)
  | .all xs p => branches (restrict xs rs) p
  | .ex _ p | .satEx _ p => branches rs p

theorem branches_sound {ρ : Val} {rs : Rows} {p : Indexed.F}
    (yes : branches rs p) (ok : Satisfies ρ rs) : Indexed.valid ρ p := by
  induction p generalizing ρ rs with
  | top => trivial
  | atom a => exact Alternative.check_sound yes ok
  | and p q ih jh =>
    obtain ⟨l,r⟩ := Bool.and_eq_true _ _ |>.mp yes
    exact ⟨ih l ok,jh r ok⟩
  | imp ps q ih =>
    intro pre
    obtain ⟨ss,m,h⟩ := Alternative.paths_cover pre
    exact ih (List.all_eq_true.mp yes _ m) ((append_sat ..).mpr ⟨h,ok⟩)
  | all xs p ih => exact fun τ => ih yes (restrict_holds ok xs τ)
  | ex xs p ih =>
    rw [Indexed.valid,Form.holds_ex]
    exact ⟨ρ,by rw [write_id]; exact ih yes ok⟩
  | satEx xs p ih =>
    rw [Indexed.valid,Form.holds_satEx]
    exact ⟨(),ρ,by rw [write_id]; exact ih yes ok⟩

def tryCases : Solver
  | .counter q => if branches [] (.imp q.premises q.goal) then .unsat else .unknown
  | .model _ => .unknown

theorem tryCases_trusted : Trusted tryCases := by
  constructor
  · intro q proof
    simp [tryCases] at proof
    rintro ⟨w,ρ,pre,no⟩
    cases w
    exact no (branches_sound (ρ := ρ) proof (by simp [Satisfies]) pre)
  · intro _ h; contradiction

/-- The two procedures can fail independently. -/
def fallback (a b : Solver) : Solver :=
  fun r => match a r with
    | .unknown => b r
    | result => result

theorem fallback_trusted {a b : Solver} (ha : Trusted a) (hb : Trusted b) :
    Trusted (fallback a b) := by
  constructor
  · intro q h
    cases e : a (.counter q) with
    | unsat => exact ha.1 _ e
    | sat => simp [fallback,e] at h
    | unknown => exact hb.1 _ (by simpa [fallback,e] using h)
  · intro p h
    cases e : a (.model p) with
    | sat => exact ha.2 _ e
    | unsat => simp [fallback,e] at h
    | unknown => exact hb.2 _ (by simpa [fallback,e] using h)

def piecewise := fallback solve tryCases

theorem piecewise_trusted : Trusted piecewise :=
  fallback_trusted trusted tryCases_trusted

end InvarGenT.Linear
