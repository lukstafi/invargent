import InvarGenT.Progress.Allocation

namespace InvarGenT.Progress.Tower
open Runtime
open Runtime.Spiral (tower step rhs scheme)

def dict : Table where
  tag _ := 0
  code _ := 0
  blockAt _ := some step
  fnAt _ := none

def engine := dict.machine noCalls
def root := engine.recursive blank 0 rhs

def peel : Nat → Pat
  | 0 => .bind 1
  | d+1 => .ctor step fun _ => peel d

def view (d : Nat) := Expr.letIn (peel d) (.var 0) (.var 1)
def test (d : Nat) := Expr.letRec 0 scheme rhs (view d)

theorem fit (d : Nat) (n : Int) : (peel d).Fits (tower n) := by
  induction d generalizing n with
  | zero => exact .bind _ _
  | succ d ih => exact .ctor (k := step) n fun _ _ _ => ih (n-1)

theorem payload (d : Nat) (n : Int) {Δ} (h : (peel d).Binds (tower n) Δ) :
    Δ = [(1,tower (n-d))] := by
  induction d generalizing n Δ with
  | zero =>
    rw [peel] at h
    cases h
    simp
  | succ d ih =>
    rw [← Pat.up_iff,peel,Pat.up] at h
    obtain ⟨m,_,fields,eq,_,rfl,parts⟩ := h
    have id : (m : Int) = n := (List.cons.inj (Ty.data.inj eq).2.2).1
    subst n
    change Int at m
    change fields ⟨0,by decide⟩ ++ [] = _
    rw [List.append_nil,ih (m-1) ((Pat.up_iff ..).mp (parts _))]
    congr 3
    omega

theorem typed (inv : Invariant) (d : Nat) (n : Int) :
    Typed inv true empty (test d) (tower (n-d)) := by
  refine .letRec (fun _ => trivial) (Spiral.instances inv) ⟨_,n,rfl⟩ ?_
  refine .letIn (s := tower n) (.var ⟨n,rfl⟩) (.arm (.inr (fit d n)) ?_)
  intro Δ matches' _
  rw [payload d n matches']
  exact .guards Fin.elim0 Fin.elim0 (fun j => Fin.elim0 j) (fun j => Fin.elim0 j)
    (fun _ => .var rfl)

theorem closed : dict.Closed where
  blocks := by intro i k eq; cases eq; rfl
  functions := fun _ _ h => by contradiction

theorem mem : engine.Storage dict.scope := Table.storage _ closed noCalls

theorem built : Build engine.heap (blank.push 0 root) rhs root :=
  mem.recursive blank 0 _ ⟨rfl,fun _ => trivial⟩ (fun _ => trivial) (fun _ => trivial)

theorem every_index (inv : Invariant) (n : Int) :
    Has inv noExternals engine.heap root (tower n) :=
  recursive_allocation (Γ := empty) (σ := scheme) (x := 0) (ρ := blank) (e := rhs)
    (fun _ _ h => h.elim) (fun _ => trivial) built (Spiral.instances inv) _ ⟨n,rfl⟩

theorem cycle : engine.heap root = .block step (fun _ => root) := by
  cases built with
  | block eq children =>
    rename_i fields
    have same (i) : fields i = root := by
      have child := children i
      generalize fields i = v at child ⊢
      cases child
      rfl
    rw [eq,funext same]

theorem known (d : Nat) : dict.scope.pattern (peel d) := by
  induction d with
  | zero => trivial
  | succ _ ih => exact ⟨rfl,fun _ => ih⟩

theorem hit (d : Nat) : Matches engine.heap (peel d) root [(1,root)] := by
  induction d with
  | zero => exact .bind ..
  | succ d ih => exact .block (vs := fun _ => [(1,root)]) cycle (fun _ => ih)

/-- Pattern depth is independent of evaluation depth. Any finite
    number of steps around the cycle binds the original address. -/
theorem readback (d k : Nat) : engine.run (k+3) blank (test d) = .value root := by
  have ok := (Machine.probe_iff mem (known d)).mpr (hit d)
  have first : engine.run (k+1) (blank.push 0 (engine.recursive blank 0 rhs)) (.var 0) =
      .value root := rfl
  rw [test,Machine.run,Machine.step,view,Machine.run,Machine.step,first]
  simp only [Bind.bind,Outcome.thenRun,ok]
  rfl

def observe (d : Nat) : Outcome Mark :=
  engine.run 3 blank (test d) >>= fun v => .value (v [])

end InvarGenT.Progress.Tower

namespace InvarGenT.Progress.Tower
open Runtime View
open Runtime.Spiral (tower step rhs scheme)

def declared (k : Ctor) := k = step

theorem coverage (d : Nat) (possible : Ty → Prop) (n : Int) :
    (Matrix.opening (peel d)).covers declared possible d (tower n) := by
  induction d generalizing n with
  | zero => exact fun _ _ => (Matrix.opening_iff ..).mpr ⟨_,.bind⟩
  | succ d ih =>
    intro a legal
    generalize eq : tower n = t at legal
    cases legal with
    | scalar _ plain => rw [← eq] at plain; exact False.elim plain
    | @block _ k m _ fields inSig _ children =>
      change k = step at inSig
      subst k
      change Int at m
      obtain ⟨Δ,found⟩ := (Matrix.opening_iff ..).mp
        (ih ((m : Int)-1) _ (children ⟨0,by decide⟩))
      apply (Matrix.opening_iff ..).mpr
      refine ⟨_,.block (parts := fun _ => Δ) (fun i => ?_)⟩
      have : i = ⟨0,by decide⟩ := Subsingleton.elim (α := Fin 1) _ _
      rw [this]
      exact found

theorem total (d : Nat) (possible : Ty → Prop) :
    Coverage.total ⟨declared,possible⟩ (test d) := by
  refine ⟨fun _ => trivial,?_,trivial,trivial⟩
  intro t fit
  cases d with
  | zero => exact ⟨0,fun _ _ => (Matrix.opening_iff ..).mpr ⟨_,.bind⟩⟩
  | succ d =>
    rcases fit with bad|yes
    · contradiction
    rw [peel] at yes
    cases yes with
    | ctor n => exact ⟨_,coverage _ _ n⟩

end InvarGenT.Progress.Tower
