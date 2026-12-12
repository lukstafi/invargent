import InvarGenT.Symbolic.Pick
import InvarGenT.Symbolic.Opposite

namespace InvarGenT.Symbolic.SortModel
open Form
variable {M : SortModel}

def dropName (x : Name) (xs : List Name) := xs.filter (· != x)

theorem rotate {L : Language} {x : Name} {xs : List Name} (m : x ∈ xs)
    (w : L.World) (ρ : Values L) (p : Form L) :
    Holds w ρ (.ex xs p) ↔ Holds w ρ (.ex (x :: dropName x xs) p) := by
  rw [holds_ex,holds_ex]
  apply exists_congr
  intro τ
  have eq : write xs ρ τ = write (x :: dropName x xs) ρ τ := by
    funext y
    by_cases h : y = x
    · subst y; simp [write,m]
    · simp [write,h,dropName]
  rw [eq]

/-- Each pass looks for an exposed equation. The fuel controls the
    amount of simplification and has no logical meaning. -/
def step (xs : List Name) (p : Form M.language) :=
  match pick xs p with
  | some b => eliminate b.x (dropName b.x xs) b.t b.rest
  | none => miniscope false xs p

theorem step_iff (xs : List Name) (p : Form M.language)
    (w : M.World) (ρ : Values M.language) :
    Holds w ρ (step xs p) ↔ Holds w ρ (.ex xs p) := by
  unfold step
  split
  · rename_i eq
    obtain ⟨m,n,h⟩ := picked eq
    rw [eliminate_iff (by simp [dropName]) n,rotate m w ρ p,holds_ex,holds_ex]
    exact exists_congr fun _ => (h w _).symm
  · exact mini_iff ..

/-- SatEx must retain the one shared world even when all the named
    variables disappear. -/
def satStep (xs : List Name) (p : Form M.language) :=
  match pick xs p with
  | some b =>
    match attempt b.x b.t b.rest with
    | some q => miniscope true (dropName b.x xs) q
    | none => miniscope true xs p
  | none => miniscope true xs p

theorem satStep_iff (xs : List Name) (p : Form M.language)
    (w : M.World) (ρ : Values M.language) :
    Holds w ρ (satStep xs p) ↔ Holds w ρ (.satEx xs p) := by
  unfold satStep
  split
  · rename_i eq
    split
    · rename_i ok
      obtain ⟨m,n,h⟩ := picked eq
      rw [sat_mini_iff,holds_satEx,holds_satEx]
      apply exists_congr
      intro v
      have eq' := (rotate m v ρ p).trans (exists_congr fun _ => h v _)
      refine Iff.trans ?_ eq'.symm
      exact (exists_congr fun _ => attempt_iff ok v _).trans
        ((binding _ _).solve (by simp [binding,dropName]) n _ v ρ).symm
    · exact sat_mini_iff ..
  · exact sat_mini_iff ..

def pass : Form M.language → Form M.language
  | .top => .top
  | .atom a => .atom a
  | .and p q => .and (pass p) (pass q)
  | .imp ps p => .imp (opposite ps) (pass p)
  | .all xs p => .all xs (pass p)
  | .ex xs p => step xs (pass p)
  | .satEx xs p => satStep xs (pass p)

theorem pass_iff (p : Form M.language) (w : M.World) (ρ : Values M.language) :
    Holds w ρ (pass p) ↔ Holds w ρ p := by
  induction p generalizing w ρ with
  | and p q ih jh => exact and_congr (ih w ρ) (jh w ρ)
  | imp ps p ih => exact imp_congr (opposite_iff w ρ ps) (ih w ρ)
  | all xs p ih => exact forall_congr' fun _ => ih w _
  | ex xs p ih => exact (step_iff ..).trans (exists_congr fun _ => ih w _)
  | satEx xs p ih =>
    exact (satStep_iff ..).trans (exists_congr fun v => exists_congr fun _ => ih v _)
  | _ => rfl

def simplify : Nat → Form M.language → Form M.language
  | 0, p => p
  | n+1, p => simplify n (pass p)

theorem simplify_iff (n : Nat) (p : Form M.language) (w : M.World) (ρ : Values M.language) :
    Holds w ρ (simplify n p) ↔ Holds w ρ p := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => exact (ih (pass p)).trans (pass_iff p w ρ)

end InvarGenT.Symbolic.SortModel
