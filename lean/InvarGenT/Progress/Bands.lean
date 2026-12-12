import InvarGenT.Progress.Only
import InvarGenT.Progress.Complete

namespace InvarGenT.Progress.Bands
open Runtime View
open Native.Guard (seed pick)

def declared (k : Ctor) := k = pick
def pattern := Pat.ctor pick fun _ => .bind 0
def sample (n : Int) := View.block seed pick fun _ => .leaf (.int n)

def left (t b : Int) (i : Fin 2) (_ : Fin 1) : Expr :=
  if i.val = 0 then .lit t else .add (.var 0) (.lit b)

def right (t : Int) (i : Fin 2) (_ : Fin 1) : Expr :=
  if i.val = 0 then .var 0 else .lit t

/-- Two guarded rows. For Pick n the guards are t ≤ n and n + b ≤ t. -/
def rows (t b : Int) : Matrix :=
  ⟨(fun _ : Fin 2 => pattern), fun _ => 1, left t b, right t⟩

variable {possible : Ty → Prop}

theorem single {a} (h : Legal declared possible 1 seed a) :
    ∃ n : Int, n ≤ 0 ∧ a = sample n := by
  generalize eq : seed = t at h
  cases h with
  | scalar _ no => rw [← eq] at no; exact False.elim no
  | @block _ k a n xs known guard fields =>
    change k = pick at known
    subst k
    refine ⟨n,guard,?_⟩
    unfold sample
    congr 1
    funext i
    have f := fields i
    generalize xs i = w at f ⊢
    cases f
    rfl

theorem exists_sample (n : Int) (allowed : n ≤ 0) (live : possible (.int n)) :
    Legal declared possible 1 seed (sample n) :=
  .block (k := pick) () n rfl allowed fun _ => .stop live

theorem bound (n : Int) : Capture pattern (sample n) [(0,.int n)] :=
  .block (parts := fun _ => [(0,.int n)]) (fun _ => .bind)

theorem unique {n Δ} (h : Capture pattern (sample n) Δ) : Δ = [(0,.int n)] := by
  cases h with
  | @block _ _ _ _ parts fields =>
    change (parts ⟨0,by decide⟩ ++ []) = _
    have c := fields ⟨0,by decide⟩
    generalize parts ⟨0,by decide⟩ = xs at c ⊢
    cases c
    rfl

theorem passes (n t b : Int) : (rows t b).accepts (sample n) ↔ t ≤ n ∨ n+b ≤ t := by
  constructor
  · rintro ⟨i,Δ,h,ok⟩
    rw [unique h] at ok
    change Fin 2 at i
    have test := ok (0 : Fin 1)
    obtain ⟨x,y,l,r,le⟩ := test
    have lv := computes_iff.mpr l
    have rv := computes_iff.mpr r
    by_cases hz : i.val = 0
    · simp [rows,left,right,number,hz] at lv rv
      omega
    · simp [rows,left,right,number,hz] at lv rv
      omega
  · rintro (le|le)
    · exact ⟨(0 : Fin 2),_,bound n,fun _ => ⟨t,n,.lit t,.var rfl,le⟩⟩
    · exact ⟨(1 : Fin 2),_,bound n,fun _ => ⟨n+b,t,.add (.var rfl) (.lit b),.lit t,le⟩⟩

/-- The constructor guard n ≤ 0 can close a hole between the rows.
    At positive thresholds the largest safe offset is t. -/
theorem sharp (t b : Int) (live : ∀ n, possible (.int n)) :
    (rows t b).covers declared possible 1 seed ↔ b ≤ max 1 t := by
  constructor
  · intro all
    have h := (passes _ _ _).mp (all _ (exists_sample (min 0 (t-1)) (by omega) (live _)))
    omega
  · intro le a h
    obtain ⟨n,allowed,rfl⟩ := single h
    exact (passes ..).mpr (by omega)

end InvarGenT.Progress.Bands

namespace InvarGenT.Progress.Bands
open Runtime View
open Native.Guard (seed pick)

theorem arithmetic (t b : Int) (possible) :
    (rows t b).arithmetic declared possible 1 seed := by
  intro a h i Δ cap j
  obtain ⟨n,_,rfl⟩ := single h
  rw [unique cap]
  by_cases hz : i.val = 0
  · simp only [rows,left,right,hz,if_true]
    exact ⟨_,n,.lit _,.var rfl⟩
  · simp only [rows,left,right,if_neg hz]
    exact ⟨n+b,t,.add (.var rfl) (.lit b),.lit _⟩

/-- The bound applies to real heap values. It holds independently of
    the surrounding environment saved by the closure. -/
theorem real_bound (t b : Int) {V : Type} {M : Machine V} {s : Scope}
    (mem : M.Storage s) (only : s.ctor = declared)
    (mode : Mode) (inv : Invariant) (ext : External) (ρ : Store V) :
    (∀ v, HasAt mode inv ext M.heap v seed → ¬ (rows t b).stuck M.heap M.calls ρ v) ↔
      b ≤ max 1 t := by
  let live := Live (HasAt mode inv ext M.heap)
  have all (n : Int) : live (.int n) := by
    refine ⟨M.integer n,HasAt.close ?_⟩
    rw [mem.integer]
    exact .integer _
  have deep : ∀ i, FitsDepth 1 ((rows t b).p i) := fun _ => .block (fun _ => .bind)
  have guards : (rows t b).arithmetic s.ctor live 1 seed := by
    rw [only]
    exact arithmetic t b live
  rw [← Matrix.exact_coverage mem deep guards,only]
  exact sharp _ _ all

theorem concrete_bound (t b : Int) :
    let M := Only.engine 0 1
    (∀ v, Has Controls.plain noExternals M.heap v seed →
      ¬ (rows t b).stuck M.heap M.calls Only.start v) ↔ b ≤ max 1 t := by
  refine real_bound _ _ (Table.storage _ (Only.closed 0 1) noCalls) ?_ ..
  funext k
  exact propext (show some pick = some k ↔ k = pick by simp [eq_comm])

end InvarGenT.Progress.Bands
