import InvarGenT.Progress.Family

namespace InvarGenT.Progress.Envelope
open Indexed Screen

/-- The public tag and index are fixed. Only the field reveals the
    hidden integer, and its constructor requires that integer to be ≤ 0. -/
def packet : Decl where
  tag := 8
  result := .lit (0 : Int)
  guard := [.le (.var 7) (.lit (0 : Int))]
  arity := 1
  field _ := .int (.var 7)

def arm : Arm := .unpack packet fun _ => 0

def test (t b : Int) (annotation : Indexed.Num) (i : Fin 2) : Guard :=
  let x := Number.ref 0 [] annotation
  if i.val = 0 then ⟨.lit t,x⟩ else ⟨.add x (.lit b),.lit t⟩

def rows (t b : Int) (annotation : Indexed.Num) : Cases :=
  ⟨(fun _ : Fin 2 => arm),fun _ => 1,fun i _ => test t b annotation i⟩

def result (t b : Int) :=
  (rows t b (.var 7)).check [packet] [] (fun _ => .lit 0)

/-- The annotation on a reference contributes nothing to coverage.
    The index of the field is read from the pattern declaration. -/
theorem sharp (t b : Int) (ann : Indexed.Num) :
    (rows t b ann).family [packet] [] 8 ↔ b ≤ max 1 t := by
  simp only [Cases.family,List.all_cons,List.all_nil,Bool.and_true,
    show (packet.tag != 8) = false from rfl,Bool.false_or]
  rw [verify_iff (by rfl)]
  have tests (ρ : Val) :
      (∃ i r, (rows t b ann).rows (.block packet) i = some r ∧ trueRow ρ r) ↔
        t ≤ ρ 7 ∨ ρ 7 + b ≤ t := by
    constructor
    · rintro ⟨i,r,h,yes⟩
      change Fin 2 at i
      have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl|rfl
      · cases h
        exact .inl (yes _ (.head _))
      · cases h
        exact .inr (yes _ (.head _))
    · rintro (le | le)
      · exact ⟨(0 : Fin 2),[(.lit t,.var 7)],rfl,by simpa [trueRow] using le⟩
      · exact ⟨(1 : Fin 2),[(.app Op.add (.var 7) (.lit b),.lit t)],rfl,
          by simpa [trueRow] using le⟩
  simp only [tests]
  constructor
  · intro all
    let n := min 0 (t-1)
    have bad := all (fun _ => n) (by
      intro p m
      obtain rfl := List.mem_singleton.mp m
      exact show n ≤ 0 by unfold n; omega)
    dsimp only [n] at bad
    omega
  · intro le ρ pre
    have : ρ 7 ≤ 0 := pre _ (.head _)
    omega

theorem complete (t b : Int) (ann : Indexed.Num) :
    (rows t b ann).check [packet] [] (fun _ => .lit 0) ↔ b ≤ max 1 t := by
  rw [← sharp t b ann]
  let c := rows t b ann
  have fallback : Screen.verify [] (c.rows .any) = false := by
    change Screen.verify [] (fun _ : Fin 2 => none) = false
    decide
  have numeric : someArm c.needs = false := rfl
  have tagged : c.tagged [packet] [] (fun _ => .lit 0) = (fun _ => c.family [packet] [] 8) := by
    funext i
    rw [Cases.tagged]
    exact Bool.true_and _
  unfold Cases.check
  rw [fallback,numeric,tagged]
  simp only [Bool.false_and,Bool.false_or,some_iff]
  exact ⟨fun ⟨_,h⟩ => h,fun h => ⟨(0 : Fin 2),h⟩⟩

theorem controls :
    result 3 3 ∧ result 3 4 = false ∧ result 0 1 ∧ result 0 2 = false ∧
    (rows 0 2 (.lit (0 : Int))).check [packet] [] (fun _ => .lit 0) = false := by
  simp only [result,Bool.eq_false_iff,complete]
  decide

end InvarGenT.Progress.Envelope
