import InvarGenT.Linear.Fragment

namespace InvarGenT.Linear.Presburger
open Indexed Symbolic

abbrev Req := Request integers.language

def body : Req → Indexed.F
  | .model p => p
  | .counter q => .imp q.premises q.goal

def target : Req → QF → QF
  | .model _, p => p
  | .counter _,p => p.neg

/-- A returned valuation either witnesses a model or exhibits a
    counterexample to the implication. -/
def Matches (ρ : Val) : Req → Prop
  | .model p => Indexed.valid ρ p
  | .counter q => allHold ρ q.premises ∧ ¬ Indexed.valid ρ q.goal

theorem sat_iff (r : Req) : r.Sat ↔ ∃ ρ, Matches ρ r := by
  cases r with
  | model p | counter p =>
    constructor
    · rintro ⟨w,ρ,h⟩
      cases w
      exact ⟨ρ,h⟩
    · rintro ⟨ρ,h⟩
      exact ⟨(),ρ,h⟩

theorem target_iff {r : Req} {q : QF} (h : compile (body r) = some q) (ρ : Val) :
    (target r q).eval ρ ↔ Matches ρ r := by
  cases r with
  | model p => exact compile_iff h ρ
  | counter t =>
    rw [target,QF.eval_neg,compile_iff h,body,Indexed.valid,Form.holds_imp]
    exact Classical.not_imp

def names (r : Req) := distinct (body r).free

theorem free_iff {r : Req} {q : QF} (h : compile (body r) = some q) :
    ((target r q).someValues (names r)).eval (fun _ => 0) ↔ r.Sat := by
  rw [QF.someValues_iff,sat_iff]
  apply exists_congr
  intro ρ
  rw [target_iff h]
  let τ : Val := write (L := integers.language) (names r) (fun _ => (0 : Int)) ρ
  have agree : Agree (L := integers.language) (body r).free τ ρ :=
    fun _ m => write_in _ _ ((mem_distinct _).mpr m)
  have same := (body r).agree () agree
  cases r with
  | model => exact same
  | counter t =>
    rw [body,Form.holds_imp,Form.holds_imp] at same
    exact Classical.not_imp.symm.trans ((not_congr same).trans Classical.not_imp)

/-- Outer none means unsupported. Inner none means unsatisfiable. -/
def search (r : Req) : Option (Option Val) :=
  (compile (body r)).map fun q =>
    let p := target r q
    if (p.someValues (names r)).eval (fun _ => 0) then
      some (p.realize (names r) (fun _ => 0))
    else none

theorem search_matches {r : Req} {ρ : Val} (e : search r = some (some ρ)) : Matches ρ r := by
  obtain ⟨q,h,y⟩ := Option.map_eq_some.mp e
  dsimp only at y
  split at y
  · rename_i ok
    cases y
    exact (target_iff h _).mp (QF.realize_spec ok)
  · contradiction

def solve (r : Req) : Symbolic.Result :=
  match search r with
  | some (some _) => .sat
  | some none => .unsat
  | none => .unknown

theorem sat_sound {r : Req} (h : solve r = .sat) : r.Sat := by
  unfold solve at h
  split at h
  · rename_i ρ e
    exact (sat_iff _).mpr ⟨ρ,search_matches e⟩
  all_goals contradiction

theorem unsat_sound {r : Req} (h : solve r = .unsat) : ¬r.Sat := by
  have e : search r = some none := by
    unfold solve at h
    split at h <;> first | assumption | contradiction
  obtain ⟨q,hq,y⟩ := Option.map_eq_some.mp e
  dsimp only at y
  split at y
  · contradiction
  · exact mt (free_iff hq).mpr (by assumption)

theorem trusted : Symbolic.Trusted solve :=
  ⟨fun _ e => unsat_sound e,fun _ e => sat_sound e⟩

theorem complete {r : Req} (h : supported (body r)) : solve r ≠ .unknown := by
  obtain ⟨q,e⟩ := compile_total h
  by_cases test : ((target r q).someValues (names r)).eval (fun _ => 0) <;>
    simp [solve,search,e,test]

theorem correct {r : Req} (h : supported (body r)) :
    (solve r = .sat ↔ r.Sat) ∧ (solve r = .unsat ↔ ¬r.Sat) := by
  refine ⟨⟨sat_sound,fun yes => ?_⟩,⟨unsat_sound,fun no => ?_⟩⟩
  · cases e : solve r with
    | unknown => exact (complete h e).elim
    | sat => rfl
    | unsat => exact (unsat_sound e yes).elim
  · cases e : solve r with
    | unknown => exact (complete h e).elim
    | sat => exact (no (sat_sound e)).elim
    | unsat => rfl

end InvarGenT.Linear.Presburger
