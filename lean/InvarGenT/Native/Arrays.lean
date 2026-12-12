import InvarGenT.Native.Safety

namespace InvarGenT.Native.Arrays
open Runtime
variable {V : Type}

/-- Each array has an identifier used by a partially applied getter.
    Arrays can have different element types. Contents stay fixed. -/
structure Table (V : Type) where
  len : Nat → Nat
  elem : Nat → Ty
  slot : ∀ a, Fin (len a) → V

def array (t : Ty) (n : Int) := Ty.data 0 [t] [n]

def cells (t : Ty) (n : Nat) : Ctor where
  arity := n
  Public := Unit
  Hidden := Unit
  result _ := array t n
  datatype _ := ⟨_,_,_,rfl⟩
  guard _ _ := True
  field _ _ _ := t

def InBounds (n k : Int) := 0 ≤ k ∧ k+1 ≤ n

theorem index_iff {n : Nat} {k : Int} :
    InBounds n k ↔ ∃ i : Fin n, k = i.val := by
  unfold InBounds
  constructor
  · rintro ⟨l,r⟩
    exact ⟨⟨k.toNat,by omega⟩,by simp; omega⟩
  · rintro ⟨i,rfl⟩
    omega

namespace Table

inductive Spec (T : Table V) : Name → Ty → Ty → Prop where
  | length {t n} : Spec T 0 (array t n) (.int n)
  | get {t n k} : InBounds n k → Spec T 1 (array t n) (.arr (.int k) t)
  | read {a k} : InBounds (T.len a) k → Spec T (a+2) (.int k) (T.elem a)

def value (T : Table V) (a : Nat) : Node V :=
  .block (cells (T.elem a) (T.len a)) (T.slot a)

inductive Call (T : Table V) (heap : Heap V) : Name → V → V → Prop where
  | length {a u v} : heap u = T.value a → heap v = .integer (T.len a) → Call T heap 0 u v
  | get {a u v} : heap u = T.value a → heap v = .primitive (a+2) → Call T heap 1 u v
  | read {a u} (i : Fin (T.len a)) :
      heap u = .integer i.val → Call T heap (a+2) u (T.slot a i)

def Contents (T : Table V) (inv : Invariant) (heap : Heap V) :=
  ∀ a i, Has inv T.Spec heap (T.slot a i) (T.elem a)

variable {T : Table V} {heap : Heap V} {s : Config} {inv : Invariant}

theorem typed (ok : T.Contents inv heap) {v a} (h : heap v = T.value a) :
    Has inv T.Spec heap v (array (T.elem a) (T.len a)) := by
  apply Has.close
  rw [h]
  exact .block (k := cells (T.elem a) (T.len a)) () () trivial (ok a)

theorem shape {v a t n} (h : heap v = T.value a)
    (good : Has inv T.Spec heap v (array t n)) : t = T.elem a ∧ n = T.len a := by
  have f := good.observe
  rw [h] at f
  cases f
  exact ⟨rfl,rfl⟩

theorem contract (ok : T.Contents inv (s.view heap)) :
    Contract inv T.Spec (s.view heap) (T.Call heap) := by
  intro x u v a b spec good call
  cases call with
  | length value ret =>
    cases spec with
    | length =>
      obtain ⟨rfl,rfl⟩ := shape (s.block value) good
      apply Has.close
      rw [s.integer ret]
      exact .integer _
  | get value ret =>
    cases spec with
    | get h =>
      obtain ⟨rfl,rfl⟩ := shape (s.block value) good
      apply Has.close
      rw [s.primitive ret]
      exact .primitive (.read h)
  | read i _ =>
    cases spec with
    | read => exact ok _ i

theorem domain {a v k} (integer : heap v = .integer k) :
    (∃ t u, T.Spec (a+2) t u ∧ Has inv T.Spec heap v t) ↔ InBounds (T.len a) k := by
  constructor
  · rintro ⟨_,_,spec,good⟩
    cases spec with
    | read h =>
      rw [good.read integer]
      exact h
  · intro h
    exact ⟨_,_,.read h,Has.close (by rw [integer]; exact .integer _)⟩

/-- A successful domain check supplies an actual slot and a call
    returning that slot. It needs no termination assumption. -/
theorem access {ρ f e fn arg a k} (accurate : Accurate inv T.Spec (s.view heap))
    (ok : T.Contents inv (s.view heap))
    (ready : Ready inv T.Spec (s.view heap) ρ (s.shadow (.app f e)))
    (ef : Run s heap (T.Call heap) ρ f fn) (ea : Run s heap (T.Call heap) ρ e arg)
    (hp : heap fn = .primitive (a+2)) (integer : heap arg = .integer k) :
    ∃ i : Fin (T.len a), k = i.val ∧ T.Call heap (a+2) arg (T.slot a i) := by
  have d := call_domain accurate (contract ok) ready ef ea hp
  obtain ⟨i,rfl⟩ := index_iff.mp ((domain integer).mp d)
  exact ⟨i,rfl,.read i integer⟩

end Table
end InvarGenT.Native.Arrays

namespace InvarGenT.Native.Arrays.Table
open Runtime
variable {V : Type} {T : Table V} {heap : Heap V} {s : Config} {inv : Invariant}

/-- Both stages of array_get at a registered array. The only allocation
    needed is an address for the partial application. -/
theorem curried {ρ get arr index fn v arg a k tmp}
    (accurate : Accurate inv T.Spec (s.view heap))
    (ok : T.Contents inv (s.view heap))
    (ready : Ready inv T.Spec (s.view heap) ρ (s.shadow (.app (.app get arr) index)))
    (ef : Run s heap (T.Call heap) ρ get fn) (ea : Run s heap (T.Call heap) ρ arr v)
    (ei : Run s heap (T.Call heap) ρ index arg)
    (getter : heap fn = .primitive 1) (array : heap v = T.value a)
    (integer : heap arg = .integer k) (partialApp : heap tmp = .primitive (a+2)) :
    ∃ i : Fin (T.len a), k = i.val ∧
      Run s heap (T.Call heap) ρ (.app (.app get arr) index) (T.slot a i) ∧
      Has inv T.Spec heap (T.slot a i) (T.elem a) := by
  have first : Run s heap (T.Call heap) ρ (.app get arr) tmp :=
    .call ef ea getter (.get array partialApp)
  obtain ⟨i,h,step⟩ := access accurate ok ready first ei partialApp integer
  exact ⟨i,h,.call first ei partialApp step,Config.value_erase (ok a i)⟩

theorem out_of_bounds {ρ f e fn arg a k}
    (ef : Run s heap (T.Call heap) ρ f fn) (ea : Run s heap (T.Call heap) ρ e arg)
    (hp : heap fn = .primitive (a+2)) (integer : heap arg = .integer k)
    (bad : ¬ InBounds (T.len a) k) :
    Bad s T.Spec inv heap (T.Call heap) ρ (.app f e) :=
  .primitive ef ea hp (fun h => bad ((domain integer).mp h))

end InvarGenT.Native.Arrays.Table
