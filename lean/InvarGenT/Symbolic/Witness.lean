import InvarGenT.Symbolic.Strengthen
import InvarGenT.Symbolic.Substitute

namespace InvarGenT.Symbolic
open Form
variable {L : Language}

def inScope (scope : List Name) (b : Binding L) :=
  b.reads.all (scope.contains ·) && !scope.contains b.name

theorem scope_iff {scope : List Name} {b : Binding L} :
    inScope scope b ↔ (∀ y ∈ b.reads, y ∈ scope) ∧ b.name ∉ scope := by
  simp [inScope]

def supply (scope xs : List Name) (b : Binding L) (q : Form L) : Option (Form L) :=
  if inScope scope b && Replace.clear b xs then
    some (.all [b.name] (.imp [b.equation] (.ex xs q)))
  else none

theorem supplied {scope xs : List Name} {b : Binding L} {p q : Form L}
    (eq : supply scope xs b q = some p) (w : L.World) (ρ : Values L) :
    Holds w ρ p ↔ ∃ τ, Holds w (set (write xs ρ τ) b.name (b.value w ρ)) q := by
  unfold supply at eq
  split at eq
  · rename_i ok
    obtain ⟨s,c⟩ := (Bool.and_eq_true ..).mp ok
    obtain ⟨mem,miss⟩ := scope_iff.mp s
    have clear := (Replace.clear_iff _).mp c
    cases eq
    rw [b.pinned (fun x => miss (mem _ x)),holds_ex]
    exact exists_congr fun τ => by rw [set_write _ _ clear.1]; rfl
  · contradiction

theorem supply_sound {scope xs : List Name} {b : Binding L} {p q : Form L}
    (eq : supply scope xs b q = some p) (w : L.World) (ρ : Values L) :
    Holds w ρ p → Holds w ρ (.ex (b.name :: xs) q) := by
  rw [supplied eq]
  unfold supply at eq
  split at eq
  · rename_i ok
    rw [ex_cons ((Replace.clear_iff _).mp ((Bool.and_eq_true ..).mp ok).2).1]
    exact fun ⟨τ,h⟩ => ⟨τ,_,h⟩
  · contradiction

theorem premise {b : Binding L} (r : Replace b) {q q' : Form L}
    (success : r.apply q = some q') (w : L.World) {ρ : Values L}
    {ps : List L.Atom} (present : b.equation ∈ ps) (assume : atoms w ρ ps) :
    Holds w ρ q' ↔ Holds w ρ q := by
  rw [r.apply_iff success,b.fixed (assume _ present)]

/- A sort-specific witness may read its own input only. Each
    separate universal test succeeds but no pair of witnesses works. -/
namespace Separate

abbrev relation (s t e f : Bool) := (e ^^ f) = (s && t)

theorem each : (∀ s t e, ∃ f, relation s t e f) ∧ (∀ s t f, ∃ e, relation s t e f) := by
  decide

theorem no_pair : ¬∃ (e f : Bool → Bool), ∀ s t, relation s t (e s) (f t) := by
  rintro ⟨e,f,h⟩
  have a := h false false
  have b := h false true
  have c := h true false
  have d := h true true
  revert a b c d
  generalize e false = x
  generalize e true = y
  generalize f false = z
  generalize f true = w
  cases x <;> cases y <;> cases z <;> cases w <;> decide

end Separate
end InvarGenT.Symbolic
