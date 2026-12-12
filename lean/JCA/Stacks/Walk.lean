import JCA.Stacks.Registers

namespace JCA.Stacks

variable {Q A : Type} (c : Codec A) (M : List (Edge Q A))

/-- A path in the emitted program, counting block entries as well
    as individual transitions. Entries leave a public control state. -/
inductive Walk : Nat → Nat → Counter.Config (Control c M) → Counter.Config (Control c M) → Prop
  | refl (x) : Walk 0 0 x x
  | cons {n k x y z} : Counter.Step (compile c M) x y → Walk n k y z →
      Walk (countEntry c M x+n) (k+1) x z

namespace Walk
variable {c M} {n k m l : Nat} {x y z : Counter.Config (Control c M)}

theorem path (p : Walk c M n k x y) : Path (Counter.Step (compile c M)) k x y := by
  induction p with
  | refl => exact .refl _
  | cons s _ ih => exact .cons s ih

theorem trans (p : Walk c M n k x y) (q : Walk c M m l y z) : Walk c M (n+m) (k+l) x z := by
  induction p with
  | refl => simpa using q
  | cons s _ ih =>
    rw [Nat.add_assoc,Nat.succ_add]
    exact .cons s (ih q)

end Walk

theorem walk_of_path {k x y} (p : Path (Counter.Step (compile c M)) k x y) :
    ∃ n, Walk c M n k x y := by
  induction p with
  | refl => exact ⟨0,.refl _⟩
  | cons s _ ih =>
    obtain ⟨n,r⟩ := ih
    exact ⟨_,.cons s r⟩

end JCA.Stacks
