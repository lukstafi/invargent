import InvarGenT.Symbolic.Substitute

namespace InvarGenT.Symbolic
open Form
variable {L : Language}

/-- A fresh alias for each declared constant carried by a right side.
    The pins describe their values at the *outer* world. -/
structure Aliases (L : Language) where
  names : List Name
  pins : List L.Atom
  coords : L.World → Values L
  spec : ∀ w ρ, atoms w ρ pins ↔ Agree names ρ (coords w)

namespace Aliases
variable (a : Aliases L)

def pin (q : Form L) : Form L := .all a.names (.imp a.pins q)

theorem pin_iff (q : Form L) (w : L.World) (ρ : Values L) :
    Holds w ρ (a.pin q) ↔ Holds w (write a.names ρ (a.coords w)) q := by
  simp only [pin,holds_all,holds_imp,a.spec]
  constructor
  · intro h
    exact h (a.coords w) (fun _ m => write_in _ _ m)
  · intro h τ equal
    have same : write a.names ρ τ = write a.names ρ (a.coords w) := by
      funext x
      by_cases m : x ∈ a.names
      · exact (equal _ m).trans (write_in _ _ m).symm
      · simp [m]
    rwa [same]

/-- The substituted right side uses names in place of coordinates.
    All other parts of the formula, including its own constants,
    keep their original interpretation. -/
def Copies (b c : Binding L) :=
  ∀ w ρ, c.put w (write a.names ρ (a.coords w)) = write a.names (b.put w ρ) (a.coords w)

theorem copies_of_value {b c : Binding L} (same : c.name = b.name)
    (outside : b.name ∉ a.names)
    (equal : ∀ w ρ, same ▸ c.value w (write a.names ρ (a.coords w)) = b.value w ρ) :
    a.Copies b c := by
  intro w ρ
  unfold Binding.put
  rw [← set_write _ _ outside]
  have transport (x y : Name) (e : y = x) (v : L.Val y) (u : L.Val x) (τ : Values L)
      (ok : e ▸ v = u) : set τ y v = set τ x u := by
    subst y; subst u; rfl
  exact transport _ _ same _ _ _ (equal w ρ)

theorem under {b c : Binding L} (copy : a.Copies b c) (r : Replace c)
    {p q : Form L} (unused : ∀ y ∈ p.free, y ∉ a.names) (eq : r.apply p = some q)
    (w : L.World) (ρ : Values L) :
    Holds w ρ (a.pin q) ↔ Holds w (b.put w ρ) p := by
  rw [a.pin_iff,r.apply_iff eq,copy]
  apply Form.agree
  exact fun y m => write_out _ _ (unused y m)

/-- The equation can depend on the residual variables. The universal
    pins stay *inside* their scope and outside the fresh world. -/
theorem eliminate {b c : Binding L} (copy : a.Copies b c) (r : Replace c)
    {p q : Form L} (unused : ∀ y ∈ p.free, y ∉ a.names) (eq : r.apply p = some q)
    {xs : List Name} (distinct : b.name ∉ xs) (acyclic : b.name ∉ b.reads)
    (w : L.World) (ρ : Values L) :
    Holds w ρ (.ex xs (a.pin q)) ↔
      Holds w ρ (.ex (b.name :: xs) (.and (.atom b.equation) p)) := by
  rw [b.solve distinct acyclic,holds_ex]
  exact exists_congr fun τ => a.under copy r unused eq w (write xs ρ τ)

theorem thin (a' : Aliases L) (q : Form L)
    (kept : ∀ y ∈ q.free, y ∈ a.names ↔ y ∈ a'.names)
    (same : ∀ w, Agree a'.names (a.coords w) (a'.coords w))
    (w : L.World) (ρ : Values L) :
    Holds w ρ (a.pin q) ↔ Holds w ρ (a'.pin q) := by
  rw [pin_iff,pin_iff]
  apply Form.agree
  intro y m
  by_cases n : y ∈ a'.names
  · simp only [write_in _ _ n,write_in _ _ ((kept y m).mpr n)]
    exact same w y n
  · simp [write,kept y m,n]

end Aliases
end InvarGenT.Symbolic
