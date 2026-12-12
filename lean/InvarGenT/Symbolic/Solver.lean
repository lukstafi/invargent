import InvarGenT.Symbolic.Finite

namespace InvarGenT.Symbolic.Finite
open Form
variable {L : Language} (d : Finite L)

def valid (p : Form L) :=
  d.worlds.all fun w => (d.assignments p.free).all fun ρ => d.run w ρ p

def model (p : Form L) :=
  d.worlds.any fun w => (d.assignments p.free).any fun ρ => d.run w ρ p

theorem valid_iff (p : Form L) : d.valid p ↔ ∀ w ρ, Holds w ρ p := by
  simp only [valid,List.all_eq_true,d.run_iff,d.cover,true_implies]
  refine ⟨fun h w ρ => ?_,fun h w ρ _ => h w ρ⟩
  obtain ⟨τ,m,ag⟩ := d.covers p.free ρ
  exact (Form.agree w p ag).mpr (h w τ m)

theorem model_iff (p : Form L) : d.model p ↔ ∃ w ρ, Holds w ρ p := by
  simp only [model,List.any_eq_true,d.run_iff,d.cover,true_and]
  constructor
  · rintro ⟨w,τ,_,h⟩; exact ⟨w,τ,h⟩
  · rintro ⟨w,ρ,h⟩
    obtain ⟨τ,m,ag⟩ := d.covers p.free ρ
    exact ⟨w,τ,m,(Form.agree w p ag).mp h⟩

def solve : Request L → Result
  | .counter q => if d.valid (.imp q.premises q.goal) then .unsat else .sat
  | .model p => if d.model p then .sat else .unsat

theorem counter (q : Query L) :
    d.solve (.counter q) = .unsat ↔ ¬ (Request.counter q).Sat := by
  change _ ↔ (Request.counter q).Pass
  rw [counter_iff]
  simp [solve,d.valid_iff,Query.Valid]

theorem positive (p : Form L) :
    d.solve (.model p) = .sat ↔ (Request.model p).Sat := by
  simp [solve,d.model_iff,Request.Sat]

theorem trusted : Trusted d.solve :=
  ⟨fun q => (d.counter q).mp,fun p => (d.positive p).mp⟩

theorem total : Complete d.solve :=
  ⟨fun q => (d.counter q).mpr,fun p => (d.positive p).mpr⟩

theorem check_iff (k : Constants L) (base : L.World) (p : Form L) :
    check k d.solve p ↔ Safe [] p ∧ ∀ w ρ, Holds w ρ p := by
  constructor
  · intro h
    exact ⟨(fresh_iff _ _).mp ((Bool.and_eq_true _ _).mp h).1,sound d.trusted h⟩
  · exact fun h => complete d.total k base ((fresh_iff _ _).mpr h.1) h.2

end InvarGenT.Symbolic.Finite
