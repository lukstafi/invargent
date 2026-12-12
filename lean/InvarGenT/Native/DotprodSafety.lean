import InvarGenT.Native.Dotprod

namespace InvarGenT.Native.Dotprod
open Arrays Controls Runtime
variable {V : Type} {w : Nat} {T : Table V} {heap : Heap V} {ρ : Store V}

structure Provided (T : Table V) (heap : Heap V) (ρ : Store V) : Prop where
  length : heap (ρ 1) = .primitive 0
  left : heap (ρ 2) = T.value 0
  right : heap (ρ 3) = T.value 1
  getter : heap (ρ 4) = .primitive 1
  same : T.elem 1 = T.elem 0

theorem Provided.models {s : Config} (given : Provided T heap ρ)
    (ok : T.Contents plain (s.view heap)) :
    Models (Has plain T.Spec (s.view heap)) ρ (base (T.elem 0) (T.len 0) (T.len 1)) := by
  rintro (_|_|_|_|_|_) t inst
  · contradiction
  · obtain ⟨a,n,rfl⟩ := inst
    apply Has.close
    rw [s.primitive given.length]
    exact .primitive .length
  · change t = array (T.elem 0) (T.len 0) at inst
    rw [inst]
    exact Table.typed ok (s.block given.left)
  · change t = array (T.elem 0) (T.len 1) at inst
    rw [inst,← given.same]
    exact Table.typed ok (s.block given.right)
  · obtain ⟨a,n,i,h,rfl⟩ := inst
    apply Has.close
    rw [s.primitive given.getter]
    exact .primitive (.get h)
  · contradiction

variable {δ : Store V} {f : Expr}

theorem reached (rep : Fits w (T.len 0)) (order : T.len 0 ≤ T.len 1)
    (given : Provided T heap ρ) (ok : T.Contents plain ((Config.mk w true).view heap))
    (path : Path ⟨w,true⟩ heap (T.Call heap) ρ (run (T.len 0)) δ f) :
    Ready plain T.Spec ((Config.mk w true).view heap) δ ((Config.mk w true).shadow f) :=
  (path.replay (fun _ _ _ => trivial) (Table.contract ok)
    ⟨_,true,_,given.models ok,typed _ order rep⟩).2

theorem safe (rep : Fits w (T.len 0)) (order : T.len 0 ≤ T.len 1)
    (given : Provided T heap ρ) (ok : T.Contents plain ((Config.mk w true).view heap))
    (path : Path ⟨w,true⟩ heap (T.Call heap) ρ (run (T.len 0)) δ f) :
    ¬ Bad ⟨w,true⟩ T.Spec plain heap (T.Call heap) δ f ∧
    ¬ Overflow ⟨w,true⟩ heap (T.Call heap) δ f := by
  have ready := reached rep order given ok path
  exact ⟨no_failure (fun _ _ _ => trivial) (Table.contract ok) ready,
    no_overflow (fun _ _ _ => trivial) (Table.contract ok) ready rfl⟩

/-- For a reached read, a slot with the actual index exists. If the
    partial application has an address, the read returns that element. -/
theorem reads_slot {x a i tmp}
    (rep : Fits w (T.len 0)) (order : T.len 0 ≤ T.len 1)
    (given : Provided T heap ρ) (ok : T.Contents plain ((Config.mk w true).view heap))
    (path : Path ⟨w,true⟩ heap (T.Call heap) ρ (run (T.len 0)) δ (read x))
    (getter : heap (δ 4) = .primitive 1) (array : heap (δ x) = T.value a)
    (integer : heap (δ 0) = .integer i) (partialApp : heap tmp = .primitive (a+2)) :
    ∃ j : Fin (T.len a), i = j.val ∧
      Run ⟨w,true⟩ heap (T.Call heap) δ (read x) (T.slot a j) ∧
      Has plain T.Spec heap (T.slot a j) (T.elem a) :=
  Table.curried (fun _ _ _ => trivial) ok (reached rep order given ok path)
    (.var 4) (.var x) (.var 0) getter array integer partialApp

end InvarGenT.Native.Dotprod
