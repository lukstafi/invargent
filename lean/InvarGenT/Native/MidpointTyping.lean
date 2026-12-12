import InvarGenT.Native.Midpoint
import InvarGenT.Native.Safety
import InvarGenT.Controls

namespace InvarGenT.Native.Midpoint
open Division Runtime Controls Formula

def context (lo hi : Int) : Env
  | 0 => fun t => ∃ i k, Band 2 i k ∧ t = .arr (.int i) (.int k)
  | 1 => fun t => t = .int lo
  | 2 => fun t => t = .int hi
  | _ => fun _ => False

def direct := Expr.app (.var 0) (.add (.var 2) (.var 1))
def shifted := Expr.add (.var 1) (.app (.var 0) (.add (.var 2) (.scale (-1) (.var 1))))

variable {w : Nat} {lo hi : Int} {c : Bool}

private theorem div_app {e : Expr} {t : Ty} :
    Typed plain c (context lo hi) (.app (.var 0) e) t ↔
      ∃ m, Typed plain false (context lo hi) e (.int m) ∧ t = .int (m / 2) := by
  constructor
  · intro h
    cases h with
    | app f a =>
      cases f with
      | var inst =>
        obtain ⟨i,k,b,eq⟩ := inst
        cases eq
        rw [← (band_iff (by decide : (0 : Int) < 2)).mp b, floor_eq (by decide)]
        exact ⟨_,a,rfl⟩
  · rintro ⟨m,h,rfl⟩
    exact .app (.var ⟨m,m/2,(band_iff (by decide)).mpr (floor_eq (by decide)),rfl⟩) h

theorem direct_iff :
    Typed plain c (context lo hi) ((Config.mk w true).shadow direct) (.int (ideal lo hi)) ↔
      Fits w (hi+lo) := by
  rw [direct, Config.shadow, Config.shadow, div_app]
  constructor
  · rintro ⟨m,add,_⟩
    obtain ⟨_,_,_,fit,l,r⟩ := Config.add_iff.mp add
    cases l with
    | var x =>
      cases r with
      | var y =>
        simp [context] at x y
        simpa [x,y] using fit rfl
  · intro fits
    exact ⟨hi+lo, Config.add_iff.mpr ⟨hi,lo,rfl,fun _ => fits,.var rfl,.var rfl⟩,rfl⟩

theorem shifted_typed (a : Window w lo hi) :
    Typed plain c (context lo hi) ((Config.mk w true).shadow shifted) (.int (ideal lo hi)) := by
  obtain ⟨l,m,r⟩ := offset_bounds a
  refine Config.add_iff.mpr ⟨lo,(hi+(-1)*lo)/2,?_,fun _ => r,.var rfl,?_⟩
  · unfold ideal
    congr 1
    omega
  · exact div_app.mpr ⟨_, Config.add_iff.mpr ⟨hi,(-1)*lo,rfl,fun _ => m,.var rfl,
      Config.scale_iff.mpr ⟨lo,rfl,fun _ => l,.var rfl⟩⟩,rfl⟩

theorem checked (a : Window w lo hi) :
    Accepted Valid (gen plain false (context lo hi) ((Config.mk w true).shadow shifted)
      (.int (ideal lo hi))) := by
  rw [ideal_iff,gen_iff]
  exact shifted_typed a

variable {V : Type} {heap : Heap V} {ρ : Store V}

def Inputs (heap : Heap V) (ρ : Store V) (lo hi : Int) :=
  heap (ρ 0) = .primitive 0 ∧ heap (ρ 1) = .integer lo ∧ heap (ρ 2) = .integer hi

theorem models (s : Config) (given : Inputs heap ρ lo hi) :
    Models (Has plain (universal 2) (s.view heap)) ρ (context lo hi) := by
  rintro (_|_|_|i) t h <;> apply Has.close
  · obtain ⟨i,k,b,rfl⟩ := h
    rw [s.primitive given.1]
    exact .primitive ⟨rfl,i,k,rfl,rfl,b⟩
  · rw [h,s.integer given.2.1]
    exact .integer _
  · rw [h,s.integer given.2.2]
    exact .integer _
  · contradiction

theorem shifted_index (d : Fits w 2) (a : Window w lo hi) (rep : Represented w heap)
    (given : Inputs heap ρ lo hi) {v}
    (run : Run ⟨w,true⟩ heap (applyInt heap (word w · 2)) ρ shifted v) :
    heap v = .integer (ideal lo hi) ∧ lo ≤ ideal lo hi ∧ ideal lo hi ≤ hi := by
  have ok := run.preserves (inv := plain) (fun _ _ _ => trivial)
    (universal_contract (by decide) d rep) (models _ given) (shifted_typed (c := false) a)
  exact ⟨(Config.value_erase ok.2).integer,inside a⟩

end InvarGenT.Native.Midpoint
