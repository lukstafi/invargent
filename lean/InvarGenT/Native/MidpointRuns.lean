import InvarGenT.Native.MidpointBox

namespace InvarGenT.Native.Midpoint
open Runtime Division

inductive Addr where
  | integer (n : Int)
  | package (k : Int)
  | fn

def heap (w : Nat) : Heap Addr
  | .integer n => .integer (wrap w n)
  | .package k => .block (pack 2) (fun _ => .integer k)
  | .fn => .primitive 0

def store (lo hi : Int) : Store Addr
  | 0 => .fn
  | 1 => .integer lo
  | _ => .integer hi

theorem represented (w : Nat) : Represented w (heap w) := by
  intro v n h
  cases v <;> cases h
  exact wrap_fits _ _

variable {w : Nat} {lo hi : Int}

theorem inputs (a : Window w lo hi) : Inputs (heap w) (store lo hi) lo hi := by
  have p : (0:Int) < 2^w := Int.pow_pos (by decide)
  obtain ⟨_,_,_⟩ := a
  exact ⟨rfl,congrArg Node.integer (wrap_iff.mpr (by unfold Fits; omega)),
    congrArg Node.integer (wrap_iff.mpr (by unfold Fits; omega))⟩

def unboxedCalls (w : Nat) := applyInt (heap w) (word w · 2)
def boxedCalls (w : Nat) := applyBox (heap w) w 2

theorem direct_run (d : Fits w 2) (a : Window w lo hi) :
    Run ⟨w,true⟩ (heap w) (unboxedCalls w) (store lo hi) direct (.integer (simple w lo hi)) := by
  have given := inputs a
  have fit : Fits w (simple w lo hi) := by
    rw [simple,word_eq (by decide) d (wrap_fits ..)]
    exact quotient_fits (by decide) (wrap_fits ..)
  refine .call (arg := .integer (hi+lo)) (x := 0) (.var 0)
    (.add (.var 2) (.var 1) given.2.2 given.2.1 (.inl rfl) rfl) rfl ?_
  exact ⟨rfl,_,rfl,congrArg Node.integer (wrap_iff.mpr fit)⟩

private theorem difference (calls : Calls Addr) (a : Window w lo hi) :
    Run ⟨w,true⟩ (heap w) calls (store lo hi) distance (.integer (hi + (-1)*lo)) := by
  have given := inputs a
  have neg : heap w (.integer ((-1)*lo)) = .integer ((-1)*lo) :=
    congrArg Node.integer (wrap_iff.mpr (offset_bounds a).1)
  exact .add (.var 2) (.scale (v := .integer ((-1)*lo)) (.var 1) given.2.1 (.inl rfl) rfl)
    given.2.2 neg (.inl rfl) rfl

private theorem half (d : Fits w 2) (a : Window w lo hi) :
    unboxedCalls w 0 (.integer (hi + (-1)*lo)) (.integer ((hi + (-1)*lo)/2)) := by
  have fit := (offset_bounds a).2.1
  have fq := quotient_fits (by decide : (0:Int) < 2) fit
  rw [floor_eq (by decide)] at fq
  refine ⟨rfl,_,congrArg Node.integer (wrap_iff.mpr fit),?_⟩
  change Node.integer (wrap w ((hi + (-1)*lo)/2)) =
    Node.integer (V := Addr) (word w (hi + (-1)*lo) 2)
  rw [word_eq (by decide) d fit,floor_eq (by decide),wrap_iff.mpr fq]

private theorem output (a : Window w lo hi) :
    heap w (.integer ((hi + (-1)*lo)/2)) = .integer ((hi + (-1)*lo)/2) := by
  have fit := (offset_bounds a).2.1
  have fq := quotient_fits (by decide : (0:Int) < 2) fit
  rw [floor_eq (by decide)] at fq
  exact congrArg Node.integer (wrap_iff.mpr fq)

theorem shifted_run (d : Fits w 2) (a : Window w lo hi) :
    Run ⟨w,true⟩ (heap w) (unboxedCalls w) (store lo hi) shifted (.integer (ideal lo hi)) := by
  have eq : ideal lo hi = lo + (hi + (-1)*lo)/2 := by unfold ideal; omega
  rw [eq]
  exact .add (.var 1) (.call (.var 0) (difference _ a) rfl (half d a))
    (inputs a).2.1 (output a) (.inl rfl) rfl

theorem boxed_run (d : Fits w 2) (a : Window w lo hi) :
    Run ⟨w,true⟩ (heap w) (boxedCalls w) (store lo hi) shiftedBox (.integer (ideal lo hi)) := by
  let q := (hi + (-1)*lo)/2
  have eq : ideal lo hi = lo + q := by unfold ideal q; omega
  have matchBox : Matches (heap w) unbox (.package q) [(3,.integer q)] :=
    Matches.block (heap := heap w) (v := .package q) (k := pack 2) (args := fun _ => .bind 3)
      (fields := fun _ => Addr.integer q) (vs := fun _ => [(3,Addr.integer q)])
      rfl (fun _ => .bind 3 (Addr.integer q))
  have call : boxedCalls w 0 (.integer (hi + (-1)*lo)) (.package q) := ⟨_,half d a,rfl⟩
  rw [eq]
  exact .letIn (.call (.var 0) (difference _ a) rfl call) matchBox
    (.add (.var 1) (.var 3) (inputs a).2.1 (output a) (.inl rfl) rfl)

end InvarGenT.Native.Midpoint
