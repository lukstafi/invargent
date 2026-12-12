import InvarGenT.Native.MidpointTyping

namespace InvarGenT.Native.Midpoint
open Division Runtime Controls Formula
variable {w : Nat} {lo hi : Int}

def packedContext (lo hi : Int) : Env :=
  (context lo hi).push 0 (fun t => ∃ i, t = .arr (.int i) (box 2 i))

def unbox := Pat.ctor (pack 2) (fun _ => .bind 3)
def distance := Expr.add (.var 2) (.scale (-1) (.var 1))
def shiftedBox := Expr.letIn unbox (.app (.var 0) distance) (.add (.var 1) (.var 3))

private theorem names {u Δ} (b : Pat.Binds (.bind 3) u Δ) :
    Δ = [(3,u)] := by cases b; rfl

theorem payload {n : Int} {Δ} (b : Pat.Binds unbox (box 2 n) Δ) :
    Δ = [(3,.int (n/2))] := by
  cases b with
  | ctor _ k fields guard args =>
    have eq := ((band_iff (by decide : (0 : Int) < 2)).mp guard).symm.trans (floor_eq (by decide))
    have entry : fields ⟨0,by decide⟩ = [(3, .int k)] := names (args _)
    change fields ⟨0,by decide⟩ ++ [] = _
    rw [entry, List.append_nil, eq]

/-- The consumer uses the unique floor even though the primitive
    reveals the quotient only when the package is opened. -/
theorem shifted_box_typed (a : Window w lo hi) :
    Typed plain false (packedContext lo hi) ((Config.mk w true).shadow shiftedBox)
      (.int (ideal lo hi)) := by
  obtain ⟨l,m,r⟩ := offset_bounds a
  refine .letIn (s := box 2 (hi + (-1)*lo))
    (.app (s := .int (hi + (-1)*lo)) (.var ⟨_,rfl⟩) ?_) (.arm ?_ ?_)
  · exact Config.add_iff.mpr ⟨hi,(-1)*lo,rfl,fun _ => m,.var rfl,
      Config.scale_iff.mpr ⟨lo,rfl,fun _ => l,.var rfl⟩⟩
  · exact .inr (.ctor (k := pack 2) (hi + (-1)*lo) (fun _ _ _ => .bind _ _))
  · intro Δ b _
    rw [payload b]
    refine .guards Fin.elim0 Fin.elim0 (fun j => Fin.elim0 j) (fun j => Fin.elim0 j) ?_
    intro _
    exact Config.add_iff.mpr ⟨lo,(hi+(-1)*lo)/2,by unfold ideal; congr 1; omega,
      fun _ => r,.var rfl,.var rfl⟩

variable {V : Type} {heap : Heap V} {ρ : Store V}

theorem packed_models (s : Config) (given : Inputs heap ρ lo hi) :
    Models (Has plain (existential 2) (s.view heap)) ρ (packedContext lo hi) := by
  rintro (_|_|_|i) t h <;> apply Has.close
  · obtain ⟨i,rfl⟩ := h
    rw [s.primitive given.1]
    exact .primitive ⟨rfl,i,rfl,rfl⟩
  · change t = .int lo at h
    rw [h,s.integer given.2.1]
    exact .integer _
  · change t = .int hi at h
    rw [h,s.integer given.2.2]
    exact .integer _
  · contradiction

theorem shifted_box_index (d : Fits w 2) (a : Window w lo hi) (rep : Represented w heap)
    (given : Inputs heap ρ lo hi) {v}
    (run : Run ⟨w,true⟩ heap (applyBox heap w 2) ρ shiftedBox v) :
    heap v = .integer (ideal lo hi) ∧ lo ≤ ideal lo hi ∧ ideal lo hi ≤ hi := by
  have ok := run.preserves (inv := plain) (fun _ _ _ => trivial)
    (existential_contract (by decide) d rep) (packed_models _ given) (shifted_box_typed a)
  exact ⟨(Config.value_erase ok.2).integer,inside a⟩

end InvarGenT.Native.Midpoint
