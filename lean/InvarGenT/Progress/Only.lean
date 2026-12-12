import InvarGenT.Progress.Program
import InvarGenT.Native.Guard

/- examples/only_guarded_arm.gadt. Names 10 and 11 stand for the
   two Boolean constants in the initial environment. -/
namespace InvarGenT.Progress.Only
open Runtime Formula Controls
open Native.Guard (seed pick singleton)

def base : Env := fun x t => (x = 10 ∨ x = 11) ∧ t = .bool
def start : Store Address := fun x => Address.boolean (x == 10)
def dom := Ty.arr seed .bool

def pat {k : Nat} (i : Fin (k+1)) : Pat :=
  if i.val = 0 then .ctor pick (fun _ => .bind 0) else .wild

def count {k : Nat} (i : Fin (k+1)) : Nat := if i.val = 0 then 1 else 0
def body {k : Nat} (i : Fin (k+1)) : Expr := if i.val = 0 then .var 10 else .var 11

/-- k counts fallback clauses after the guarded first arm. -/
def only (k : Nat) (t : Int) :=
  Expr.abs (n := k+1) pat count (fun _ _ => .lit t) (fun _ _ => .var 0) body

def call (n : Int) := Expr.app (.var 1) (.ctor pick (fun _ => .lit n))

def letOne (x : Name) (u : Ty) (e : Expr) :=
  Item.define (.bind x) (singleton u) e [(x,singleton u)]

def program (k : Nat) (t n : Int) :=
  [letOne 1 dom (only k t),letOne 2 .bool (call n)]

def dict (k : Nat) (t : Int) : Table where
  tag _ := 0
  code _ := 0
  blockAt _ := some pick
  fnAt _ := some (only k t)

def engine (k : Nat) (t : Int) := (dict k t).machine noCalls

theorem typed (k : Nat) (t : Int) : Typed plain true base (only k t) dom := by
  apply Judgment.abs
  intro i
  by_cases hz : i.val = 0
  · simp only [pat,count,body,hz,if_true]
    refine .arm (.inr (.ctor (k := pick) () fun _ _ _ => .bind _ _)) ?_
    intro Δ bind _
    cases bind with
    | ctor _ a fields _ field =>
      have arg := field ⟨0,by decide⟩
      have eq : fields ⟨0,by decide⟩ = [(0,Ty.int a)] := by
        generalize fields ⟨0,by decide⟩ = bs at arg ⊢
        cases arg; rfl
      change Guarded plain true (base.extend (fields ⟨0,by decide⟩ ++ [])) _ _ _ _
      rw [eq,List.append_nil]
      exact .guards (fun _ => t) (fun _ => a) (fun _ => .lit _)
        (fun _ => .var rfl) (fun _ => .var ⟨.inl rfl,rfl⟩)
  · simp only [pat,count,body,if_neg hz]
    refine .arm (.inr (.wild _)) ?_
    intro Δ bind _
    cases bind
    have none (j : Fin (if i.val = 0 then 1 else 0)) : False := by
      have := j.isLt
      simp [hz] at this
    exact .guards (fun _ => 0) (fun _ => 0) (fun j => (none j).elim) (fun j => (none j).elim)
      (fun _ => .var ⟨.inr rfl,rfl⟩)

theorem one_ok {x Γ u e} (h : Typed plain true Γ e u) : Item.OK plain Γ (letOne x u e) := by
  apply Item.OK.define
  · right
    refine ⟨fun _ _ a b => a.trans b.symm,?_⟩
    intro y hy
    obtain rfl := List.mem_singleton.mp hy
    exact fun _ _ a b => a.trans b.symm
  · exact ⟨u,rfl⟩
  · exact fun _ _ => .bind ..
  · exact fun _ eq => (show _ = u from eq).symm ▸ h
  · intro y hy
    obtain rfl := List.mem_singleton.mp hy
    exact (variable_publication ..).mpr fun _ h => h

theorem checked (k : Nat) (t : Int) {n : Int} (hn : n ≤ 0) :
    Checked Valid plain base (program k t n) := by
  refine ⟨.inl ((ideal_iff _).mpr ((Item.goal_iff ..).mpr (one_ok (typed k t)))),
    .inl ((ideal_iff _).mpr ((Item.goal_iff ..).mpr (one_ok ?_))),trivial⟩
  exact .app (s := seed) (.var rfl) (.ctor (k := pick) () n hn fun _ => .lit n)

end InvarGenT.Progress.Only

namespace InvarGenT.Progress.Only
open Runtime Formula Controls
open Native.Guard (seed pick singleton)

theorem scope_fn (k : Nat) (t : Int) : (dict k t).scope.admits (only k t) := by
  refine ⟨rfl,fun i => ⟨?_,fun _ => trivial,fun _ => trivial,?_⟩⟩
  · unfold pat
    split
    · exact ⟨rfl,fun _ => trivial⟩
    · trivial
  · unfold body
    split <;> trivial

theorem closed (k : Nat) (t : Int) : (dict k t).Closed where
  blocks := by
    intro i c h
    cases h
    rfl
  functions := by
    intro i e h
    cases h
    exact scope_fn _ _

theorem admitted (k : Nat) (t n : Int) : (dict k t).scope.program (program k t n) := by
  intro i m
  simp only [program,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  · exact ⟨trivial,scope_fn k t⟩
  · exact ⟨trivial,trivial,rfl,fun _ => trivial⟩

theorem services (k : Nat) (t : Int) : (engine k t).Services .single plain noExternals where
  accurate _ _ _ := trivial
  contract _ _ _ _ _ h := h.elim
  available _ _ _ _ h := h.elim

theorem load (k : Nat) (t : Int) {n : Int} (hn : n ≤ 0) (d : Nat) :
    let M := engine k t
    Outcome.Reports (Final M blank plain noExternals base start (program k t n))
      (Pending M.heap M.calls blank d start (program k t n))
      (Uncovered M.heap M.calls blank start (program k t n))
      (M.load blank d start (program k t n)) := by
  apply Machine.load_reports (Table.storage _ (closed k t) noCalls) (services k t)
    (admitted _ _ _) (checked_programs_are_typable valid_reliable (checked k t hn))
  · intro i m
    simp only [program,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl <;> trivial
  · rintro x _ ⟨_,rfl⟩
    exact Has.close (.boolean _)

def result (k : Nat) (t n : Int) : Outcome Mark :=
  (engine k t).load blank 3 start (program k t n) >>= fun δ => .value (δ 2 [])

theorem concrete : result 0 1 0 = .unmatched := by rfl
theorem fallback : result 1 1 0 = .value (.boolean false) := by rfl
theorem earlier : result 1 0 0 = .value (.boolean true) := by rfl

end InvarGenT.Progress.Only

namespace InvarGenT.Progress.Only
open Runtime Formula Controls

theorem no_arm {t n : Int} (h : n < t) :
    (engine 0 t).load blank 3 start (program 0 t n) = .unmatched := by
  let M := engine 0 t
  let v := M.block Native.Guard.pick (fun _ => Address.integer n)
  let probe : Option Unit := if t ≤ n then none else some ()
  let attempt (r : Option Unit) : Outcome (Option Address) :=
    Outcome.first (n := 1) (fun _ => .value r) >>= fun
    | none => .value (some (Address.boolean true))
    | some () => .value none
  have test : M.attempt (M.run 2) start v (pat (0 : Fin 1)) (fun _ : Fin 1 => .lit t)
      (fun _ => .var 0) (.var 10) = attempt probe := by rfl
  have skip : attempt probe = .value none := by
    unfold probe
    rw [if_neg (Int.not_le.mpr h)]; rfl
  have dispatch : M.dispatch (M.run 2) (M.closure start (only 0 t)) v = .unmatched := by
    let apps := fun i : Fin 1 => M.attempt (M.run 2) start v (pat i)
      (fun _ : Fin (count i) => .lit t) (fun _ => .var 0) (body i)
    have blocked : apps = fun _ => .value none := by
      funext i
      rw [Subsingleton.elim i 0]
      exact test.trans skip
    have seen : M.heap (M.closure start (only 0 t)) = .closure start (only 0 t) := rfl
    rw [Machine.dispatch,seen]
    simp only [only]
    unfold apps at blocked
    rw [blocked]
    rfl
  let δ := start.publish [(1,M.closure start (only 0 t))] [(1,Native.Guard.singleton dom)]
  let save := fun w => δ.publish [(2,w)] [(2,Native.Guard.singleton .bool)]
  change ((M.dispatch (M.run 2) (M.closure start (only 0 t)) v >>= fun w =>
    .value (save w)) >>= fun δ => .value δ) = .unmatched
  rw [dispatch]
  rfl

end InvarGenT.Progress.Only

namespace InvarGenT.Progress.Only
open Runtime Formula Controls

/-- The original guard is false for every legal integer field.
    Refuelling cannot turn this missing arm into a result. -/
theorem boundary (n : Int) (hn : n ≤ 0) :
    let M := engine 0 1
    Checked Valid plain base (program 0 1 n) ∧
    Uncovered M.heap M.calls blank start (program 0 1 n) ∧
    ∀ d ≥ 3, M.load blank d start (program 0 1 n) = .unmatched := by
  have skip := no_arm (t := 1) (n := n) (by omega)
  have h := load 0 1 hn 3
  simp only [skip] at h
  refine ⟨checked 0 1 hn,h,fun d le => ?_⟩
  have bigger := (engine 0 1).load_refines blank le start (program 0 1 n)
  rw [skip] at bigger
  exact (bigger.resolve_left (by nofun)).symm

end InvarGenT.Progress.Only
