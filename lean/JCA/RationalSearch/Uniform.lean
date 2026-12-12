import JCA.RationalSearch.Family

namespace JCA.RationalSearch.Family
variable {S X I : Type} {rank : S → Nat}

theorem unique_tree (same : ∀ f g : S, f = g) (x y : Rational.Tree rank) : x = y := by
  apply Rational.Tree.bisim (fun _ _ => True) _ trivial
  intro a b _
  obtain ⟨f,xs,rfl⟩ := Rational.Tree.cases a
  obtain ⟨g,ys,rfl⟩ := Rational.Tree.cases b
  cases same f g
  exact ⟨_,_,_,rfl,rfl,fun _ => trivial⟩

variable (ss : Cover S) (xs : Cover X) (is : Cover I) (D C : I → Constraint rank X)

/-- With at most one symbol, there is at most one ground tree.
    The empty alphabet, a nonempty public roster and a nonempty
    row roster together preclude an activation witness. -/
def trivialCase := !ss.items.isEmpty || xs.items.isEmpty || is.items.isEmpty

theorem empty_wins (same : ∀ f g : S, f = g) (ok : trivialCase ss xs is = true) :
    Accepts D C ([] : Constraint rank (X ⊕ (Fin 0 ⊕ Fin 0))) := by
  intro i
  have hi : is.items.isEmpty = false := List.isEmpty_eq_false_iff.mpr
    (List.ne_nil_of_mem (is.complete i))
  have has : Nonempty (X → Rational.Tree rank) := by
    simp [trivialCase,hi] at ok
    rcases ok with h | h
    · obtain ⟨f,_,_⟩ := List.exists_cons_of_ne_nil h
      exact ⟨fun _ => tree (n := 1) (fun _ => ⟨f,fun _ => 0⟩) 0⟩
    · exact ⟨fun x => False.elim (by have := xs.complete x; rw [h] at this; contradiction)⟩
  obtain ⟨v⟩ := has
  exact ⟨⟨v,⟨Sum.elim Fin.elim0 Fin.elim0,by simp [Rational.Holds]⟩,
    fun _ _ => unique_tree same _ _⟩,fun _ _ _ _ _ => unique_tree same _ _⟩

theorem vacuous_or_inhabited (h : Answer D C) : trivialCase ss xs is = true := by
  obtain ⟨_,_,ok⟩ := h
  cases hi : is.items with
  | nil => simp [trivialCase,hi]
  | cons i _ =>
    cases hx : xs.items with
    | nil => simp [trivialCase,hx]
    | cons x _ =>
      obtain ⟨v,_,_⟩ := (ok i).1
      obtain ⟨f,_,_⟩ := Rational.Tree.cases (v x)
      have ne := List.ne_nil_of_mem (ss.complete f)
      simp [trivialCase,ne]

variable [DecidableEq S]

def distinguish : Option (Alphabet S) :=
  match ss.items with
  | [] => none
  | a :: fs => fs.findSome? fun b => if h : a ≠ b then some ⟨a,b,h⟩ else none

theorem uniform (no : distinguish ss = none) : ∀ f g : S, f = g := by
  intro f g
  have mf := ss.complete f
  have mg := ss.complete g
  rw [distinguish] at no
  cases eq : ss.items with
  | nil => rw [eq] at mf; contradiction
  | cons a fs =>
    rw [eq] at no mf mg
    have all (x : S) (m : x ∈ a :: fs) : a = x := by
      rcases List.mem_cons.mp m with rfl | mem
      · rfl
      · have h := List.findSome?_eq_none_iff.mp no x mem
        by_cases k : a ≠ x
        · simp [k] at h
        · exact Classical.byContradiction k
    exact (all f mf).symm.trans (all g mg)

variable [DecidableEq X]

def run (n : Nat) : Option (Constraint rank (X ⊕ (Fin n ⊕ Fin n))) :=
  match distinguish ss with
  | some A => stage ss xs is D C A n
  | none => if n = 0 ∧ trivialCase ss xs is then some [] else none

theorem run_sound {n : Nat} {E : Constraint rank (X ⊕ (Fin n ⊕ Fin n))}
    (hit : run ss xs is D C n = some E) : Accepts D C E := by
  unfold run at hit
  split at hit
  · exact stage_sound ss xs is D C _ hit
  · rename_i no
    split at hit
    · rename_i h
      obtain ⟨rfl,ok⟩ := h
      cases hit
      exact empty_wins ss xs is D C (uniform ss no) ok
    · contradiction

/-- Uniform finite stages for every finite signature and any
    finite family of ordinary implications. -/
theorem run_iff : (∃ n, (run ss xs is D C n).isSome = true) ↔ Answer D C := by
  constructor
  · rintro ⟨n,h⟩
    obtain ⟨E,ok⟩ := Option.isSome_iff_exists.mp h
    exact ⟨_,E,run_sound ss xs is D C ok⟩
  · intro h
    cases k : distinguish ss with
    | some A =>
      obtain ⟨n,ok⟩ := (stage_iff ss xs is D C A).mpr h
      exact ⟨n,by simpa [run,k] using ok⟩
    | none => exact ⟨0,by simp [run,k,vacuous_or_inhabited ss xs is D C h]⟩

end JCA.RationalSearch.Family

namespace JCA.RationalSearch.Family

private def vacant (_ : Fin 0) : Nat := 0
private def noneWritten (_ : Fin 1) : Constraint vacant (Fin 1) := []
private def noNames (_ : Fin 1) : Constraint vacant (Fin 0) := []

#guard !(run (range 0) (range 1) (range 1) noneWritten noneWritten 0).isSome
#guard (run (range 0) (range 0) (range 1) noNames noNames 0).isSome

private def unary (_ : Fin 1) : Nat := 1
private def equal (_ : Fin 3) : Constraint unary (Fin 2) := [⟨.hole 0,.hole 1⟩]

-- A single unary symbol, no constant, three rows and one infinite tree.
#guard (run (range 1) (range 2) (range 3) equal equal 0).isSome

end JCA.RationalSearch.Family
