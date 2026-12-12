import Std

/- Boolean comparisons over a fixed set of variables. Keep the original
   formula trees. Distributing meets over joins before the search could
   already multiply the number of clauses exponentially. -/
namespace InvarGenT.Lattice.Multi

abbrev Bits (α : Type) := α → Bool

namespace Bits
variable {α : Type}

def Below (a b : Bits α) := ∀ x, a x → b x
def flip (a : Bits α) : Bits α := fun x => !a x

theorem Below.refl (a : Bits α) : Below a a := fun _ h => h
theorem Below.trans {a b c : Bits α} (h : Below a b) (k : Below b c) : Below a c :=
  fun x yes => k x (h x yes)

theorem Below.flip {a b : Bits α} (h : Below a b) : Below (flip b) (flip a) := by
  intro x
  simp only [Bits.flip,Bool.not_eq_true']
  exact fun neg => Bool.eq_false_iff.mpr (fun yes => Bool.eq_false_iff.mp neg (h _ yes))

@[simp] theorem flip_flip (a : Bits α) : flip (flip a) = a := by funext x; simp [flip]

end Bits

inductive Circuit (α : Type) where
  | bit (x : α)
  | lit (b : Bool)
  | both (s t : Circuit α)
  | either (s t : Circuit α)

namespace Circuit

variable {α : Type} {a b : Bits α}

def read (a : Bits α) : Circuit α → Bool
  | .bit x => a x
  | .lit c => c
  | .both l r => l.read a && r.read a
  | .either l r => l.read a || r.read a

def dual : Circuit α → Circuit α
  | .bit x => .bit x
  | .lit c => .lit (!c)
  | .both l r => .either l.dual r.dual
  | .either l r => .both l.dual r.dual

theorem dual_read (t : Circuit α) (a : Bits α) :
    t.dual.read a = !t.read a.flip := by
  induction t <;> simp_all [dual,read,Bits.flip]

@[simp] theorem dual_dual (t : Circuit α) : t.dual.dual = t := by
  induction t <;> simp_all [dual]

theorem monotone (h : a.Below b) (t : Circuit α) (yes : t.read a) : t.read b := by
  induction t with
  | bit x => exact h x yes
  | lit => exact yes
  | both l r ih jh =>
    obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp yes
    exact Bool.and_eq_true_iff.mpr ⟨ih x,jh y⟩
  | either l r ih jh =>
    exact (Bool.or_eq_true ..).mpr (((Bool.or_eq_true ..).mp yes).imp ih jh)

def support : Circuit α → List α
  | .bit x => [x]
  | .lit _ => []
  | .both l r | .either l r => l.support ++ r.support

@[simp] theorem dual_support (t : Circuit α) : t.dual.support = t.support := by
  induction t <;> simp_all [dual,support]

def nodes : Circuit α → Nat
  | .bit _ | .lit _ => 1
  | .both l r | .either l r => l.nodes + r.nodes + 1

/-- To make a conjunction true, start with one false conjunct. For a
    false disjunction either side might be the one a solution will use. -/
def repair (a : Bits α) : Circuit α → List α
  | .bit x => if a x then [] else [x]
  | .lit _ => []
  | .both l r => if l.read a then r.repair a else l.repair a
  | .either l r => l.repair a ++ r.repair a

def width : Circuit α → Nat
  | .bit _ => 1
  | .lit _ => 0
  | .both l r => max l.width r.width
  | .either l r => l.width + r.width

theorem width_le (t : Circuit α) : t.width ≤ t.nodes := by
  induction t <;> simp only [width,nodes] <;> omega

theorem repair_width (t : Circuit α) (a : Bits α) : (t.repair a).length ≤ t.width := by
  induction t with
  | lit => exact Nat.le_refl _
  | bit x => cases h : a x <;> simp [repair,width,h]
  | both l r ih jh => simp only [repair,width]; split <;> omega
  | either l r ih jh => simp only [repair,width,List.length_append]; omega

theorem repairing {x : α} {t : Circuit α} (m : x ∈ t.repair a) :
    x ∈ t.support ∧ a x = false := by
  induction t with
  | lit => contradiction
  | bit y =>
    cases h : a y <;> simp [repair,h] at m
    subst x; exact ⟨.head _,h⟩
  | both l r ih jh =>
    rw [repair] at m
    split at m
    · exact ⟨List.mem_append_right _ (jh m).1,(jh m).2⟩
    · exact ⟨List.mem_append_left _ (ih m).1,(ih m).2⟩
  | either l r ih jh =>
    rcases List.mem_append.mp m with hl | hr
    · exact ⟨List.mem_append_left _ (ih hl).1,(ih hl).2⟩
    · exact ⟨List.mem_append_right _ (jh hr).1,(jh hr).2⟩

theorem necessary {t : Circuit α} (no : t.read a = false) (yes : t.read b) :
    ∃ x ∈ t.repair a, b x := by
  induction t with
  | lit => simp only [read] at no yes; exact (Bool.false_ne_true (no.symm.trans yes)).elim
  | bit x => exact ⟨x, by simp [repair,show a x = false from no], yes⟩
  | both l r ih jh =>
    obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp yes
    cases h : l.read a with
    | false => simpa [repair,h] using ih h x
    | true =>
      have f : r.read a = false := by simpa [read,h] using no
      simpa [repair,h] using jh f y
  | either l r ih jh =>
    obtain ⟨x,y⟩ : l.read a = false ∧ r.read a = false := by simpa [read] using no
    rcases (Bool.or_eq_true ..).mp yes with left | right
    · obtain ⟨z,m,h⟩ := ih x left
      exact ⟨z,List.mem_append_left _ m,h⟩
    · obtain ⟨z,m,h⟩ := jh y right
      exact ⟨z,List.mem_append_right _ m,h⟩

end Circuit

structure Rule (α : Type) where
  lhs : Circuit α
  rhs : Circuit α

namespace Rule
variable {α : Type} {a b : Bits α}

def holds (a : Bits α) (r : Rule α) := r.lhs.read a → r.rhs.read a
def violated (a : Bits α) (r : Rule α) := r.lhs.read a && !r.rhs.read a
def dual (r : Rule α) : Rule α := ⟨r.rhs.dual,r.lhs.dual⟩

theorem dual_iff (a : Bits α) (r : Rule α) : r.dual.holds a ↔ r.holds a.flip := by
  simp only [holds,dual,Circuit.dual_read]
  cases r.rhs.read a.flip <;> cases r.lhs.read a.flip <;> decide

theorem not_violated (a : Bits α) (r : Rule α) : ¬ r.violated a ↔ r.holds a := by
  simp only [holds,violated]
  cases r.lhs.read a <;> cases r.rhs.read a <;> decide

theorem progress {r : Rule α} (h : a.Below b) (bad : r.violated a) (good : r.holds b) :
    ∃ x ∈ r.rhs.repair a, b x := by
  obtain ⟨yes,no⟩ := Bool.and_eq_true_iff.mp bad
  exact Circuit.necessary (by simpa using no) (good (r.lhs.monotone h yes))

end Rule
end InvarGenT.Lattice.Multi
