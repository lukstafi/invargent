import InvarGenT.Progress.Complete

/- The first arm recurses. The second accepts the same argument and
   returns zero immediately. Evaluation order is observable here. -/
namespace InvarGenT.Progress.Loop
open Runtime Formula

def again := Expr.app (.var 0) (.lit 0)
def arm (i : Fin 2) := if i.val = 0 then again else Expr.lit 0

def fn := Expr.abs (n := 2) (fun _ => .wild) (fun _ => 0)
  (fun _ => Fin.elim0) (fun _ => Fin.elim0) arm

def scheme : Scheme := fun t => t = .arr (.int 0) (.int 0)
def out : Scheme := fun t => t = .int 0
def program := [Item.recursive 0 scheme fn [],Item.define (.bind 1) out again [(1,out)]]
def plain : Invariant := fun _ => True

def dict : Table where
  tag _ := 0
  code _ := 0
  blockAt _ := none
  fnAt _ := some fn

def M := dict.machine noCalls
def self := M.recursive blank 0 fn
def saved := blank.push 0 self

theorem typed : Typed plain true (empty.push 0 scheme) fn (.arr (.int 0) (.int 0)) := by
  apply Judgment.abs
  intro i
  refine .arm (.inr (.wild _)) ?_
  intro Δ b _
  cases b
  refine .guards Fin.elim0 Fin.elim0 (fun j => Fin.elim0 j) (fun j => Fin.elim0 j) ?_
  intro _
  unfold arm
  split
  · exact .app (s := .int 0) (.var rfl) (.lit 0)
  · exact .lit 0

theorem checked : Checked Valid plain empty program := by
  refine ⟨.inr ((ideal_iff _).mpr ((Item.goal_iff ..).mpr ?_)),
    .inr ((ideal_iff _).mpr ((Item.goal_iff ..).mpr ?_)),trivial⟩
  · exact .recursive trivial ⟨_,rfl⟩ (fun _ h => (show _ = _ from h).symm ▸ typed)
      (by simp)
  · apply Item.OK.define
    · right
      refine ⟨fun _ _ h g => h.trans g.symm,?_⟩
      intro x m
      obtain rfl := List.mem_singleton.mp m
      exact fun _ _ h g => h.trans g.symm
    · exact ⟨_,rfl⟩
    · exact fun _ _ => .bind ..
    · rintro _ rfl
      exact .app (s := .int 0) (.var rfl) (.lit 0)
    · intro x m
      obtain rfl := List.mem_singleton.mp m
      exact (variable_publication ..).mpr fun _ h => h

theorem admitted : dict.scope.admits fn := by
  refine ⟨rfl,fun i => ⟨trivial,fun j => Fin.elim0 j,fun j => Fin.elim0 j,?_⟩⟩
  unfold arm
  split
  · exact ⟨trivial,trivial⟩
  · trivial

theorem closed : dict.Closed where
  blocks _ _ := by nofun
  functions := by
    intro i e h
    cases h
    exact admitted

theorem known : dict.scope.program program := by
  intro i m
  simp only [program,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  · exact ⟨trivial,admitted,by simp⟩
  · exact ⟨trivial,trivial,trivial⟩

theorem mem : M.Storage dict.scope := Table.storage dict closed noCalls
theorem svc : M.Services .single plain noExternals where
  accurate _ _ _ := trivial
  contract _ _ _ _ _ h := h.elim
  available _ _ _ _ h := h.elim

theorem built : Build M.heap saved fn self := mem.recursive blank 0 fn admitted trivial trivial

theorem reads : M.heap (saved 0) = .closure saved fn := by
  have h := built
  cases h
  assumption

theorem unordered : Eval M.heap M.calls saved again (M.integer 0) :=
  .apply (n := 2) (p := fun _ => .wild) (m := fun _ => 0)
    (l := fun _ => Fin.elim0) (r := fun _ => Fin.elim0) (e := arm)
    (saved := saved) (u := Fin.elim0) (w := Fin.elim0) (s := Fin.elim0) (t := Fin.elim0)
    1 (.var 0) (.lit (mem.integer 0)) reads (.wild _) (fun j => Fin.elim0 j)
    (fun j => Fin.elim0 j) (fun j => Fin.elim0 j) (.lit (mem.integer 0))

end InvarGenT.Progress.Loop

namespace InvarGenT.Progress.Loop
open Runtime Formula

theorem running : M.Running saved again := by
  intro d
  induction d with
  | zero => rfl
  | succ d ih =>
    cases d with
    | zero => rfl
    | succ d =>
      change M.dispatch (M.run (d+1)) (saved 0) (M.integer 0) = .cutoff
      rw [Machine.dispatch,reads]
      have first : M.attempt (M.run (d+1)) saved (M.integer 0) .wild
          Fin.elim0 Fin.elim0 (arm 0) = .cutoff := by
        change (M.run (d+1) saved again >>= fun v => .value (some v)) = .cutoff
        rw [ih]
        rfl
      simp only [fn,Outcome.first,first,bind,Outcome.thenRun]

theorem never (d : Nat) : M.load blank d blank program = .cutoff := by
  change ((M.run d saved again >>= fun w =>
    .value (saved.publish [(1,w)] [(1,out)])) >>= fun δ => .value δ) = .cutoff
  rw [running d]
  rfl

theorem diverges : M.Diverges blank blank program := by
  have ok := checked_programs_are_typable valid_reliable checked
  have supply : ∀ i ∈ program, Supplies plain noExternals M.heap blank i := by
    intro i m
    simp only [program,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl <;> trivial
  have env : Models (Has plain noExternals M.heap) blank empty := fun _ _ h => h.elim
  rcases Machine.classification mem svc known ok supply env with
    ⟨_,_,n,h⟩ | ⟨_,n,h⟩ | infinite
  · have := h n (Nat.le_refl _)
    rw [never] at this
    contradiction
  · have := h n (Nat.le_refl _)
    rw [never] at this
    contradiction
  · exact infinite

end InvarGenT.Progress.Loop

namespace InvarGenT.Progress.Loop

theorem covered (P : Coverage) : P.program program := by
  intro i m
  simp only [program,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  · refine ⟨⟨?_,?_⟩,by simp⟩
    · intro _ _ _
      exact ⟨0,fun _ _ => ⟨(0 : Fin 2),_,.wild,fun j => Fin.elim0 j⟩⟩
    · intro i
      refine ⟨fun j => Fin.elim0 j,fun j => Fin.elim0 j,?_⟩
      unfold arm
      split
      · exact ⟨trivial,trivial⟩
      · trivial
  · refine ⟨⟨trivial,trivial⟩,.int 0,0,rfl,fun _ _ => ?_⟩
    exact (Matrix.opening_iff ..).mpr ⟨_,.bind⟩

/-- A successful relational evaluation is compatible with divergence
    of a first-passing-arm execution. -/
theorem difference :
    Runtime.Eval M.heap M.calls saved again (M.integer 0) ∧
    M.Infinite saved again ∧ ¬ M.Returns saved again := by
  have step : Runtime.Focus M.heap M.calls blank blank program saved again :=
    .later (.recursive built) .definition
  have supplied : ∀ i ∈ program, Runtime.Supplies plain noExternals M.heap blank i := by
    intro i m
    simp only [program,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl <;> trivial
  have ready := step.ready svc.accurate svc.contract supplied
    (checked_programs_are_typable valid_reliable checked) (fun _ _ h => h.elim)
  refine ⟨unordered,Machine.infinite mem svc (Scope.focus known step) ready running,?_⟩
  rintro ⟨_,_,n,h⟩
  have := h n (Nat.le_refl _)
  rw [running n] at this
  contradiction

end InvarGenT.Progress.Loop
