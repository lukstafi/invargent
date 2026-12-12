import JCA.BinaryCode.RoundTrip

namespace JCA.BinaryCode.Controls
open RationalReplay Parse

/-- The one-state tree with two self-pointers has no finite left spine. -/
def full : B := Rational.Tree.coiter (rank := bit)
  (fun _ : Unit => ⟨true,fun _ => ()⟩) [()] (by simp) ()

theorem full_fork : full = bin.fork full full := by
  have h : full = Rational.Tree.node true (fun _ => full) :=
    Rational.Tree.unfold_coiter (rank := bit)
      (fun _ : Unit => ⟨true,fun _ => ()⟩) [()] (by simp) ()
  exact h.trans (fork_eta _)

theorem not_even : ¬ Even full := by
  intro h
  generalize eq : full = t at h
  induction h with
  | atom => exact atom_ne _ _ (eq.symm.trans full_fork)
  | step _ _ _ ih =>
    have e := (fork_inj (full_fork.symm.trans eq)).1
    exact ih (fork_inj (full_fork.symm.trans e)).1

theorem no_pair : split full = none := by
  cases h : split full with
  | none => rfl
  | some p =>
    obtain ⟨_,_,eq,_,even⟩ := split_iff.mp h
    have e := (fork_inj (full_fork.symm.trans eq)).1
    rw [← (fork_inj (full_fork.symm.trans e)).2] at even
    exact (not_even even).elim

variable {S : Type} {r : S → Nat} (K : Code r)

theorem not_encoded (t : Rational.Tree r) : K.encode t ≠ full := by
  intro eq
  apply not_even
  rw [← eq]
  obtain ⟨g,args,rfl⟩ := Rational.Tree.cases t
  rw [K.encode_node,Code.node]
  split
  · cases K.tag g with
    | zero => exact .atom
    | succ => exact .step _ _ .atom
  · have pos := K.small K.base
    cases h : K.size with
    | zero => omega
    | succ => exact .step _ _ .atom

/-- Malformed cyclic input is permitted. No parser branch accepts this
    tree, so its default is exactly the default of the atom. -/
theorem default_full : K.decode full = K.decode bin.atom := by
  have same : right full = full := by
    calc
      _ = right (bin.fork full full) := congrArg right full_fork
      _ = _ := right_fork _ _
  have peelNone (k : Nat) : peel k full = none := by simp [peel,same,no_pair]
  have scan (n : Nat) : K.scan 0 n full = K.scan 0 n bin.atom := by
    cases n
    · simp [Code.scan,Code.readBody,no_pair]
    · simp [Code.scan,peelNone]
  rw [Code.decode_eq,Code.decode_eq,scan]

def left (_ : Unit) := bin.atom
def rightPort (k : Nat) (t : B) (_ : Unit) := bin.layer k t

theorem safe (k : Nat) (t : B) : Safe left (rightPort k t) :=
  fun _ => .inl ⟨rfl,k,t,rfl⟩

/-- A structural equality check on a tag would reject the second
    observation. The parity-based check accepts both. -/
theorem literal_label_fails (k : Nat) (t : B) :
    ∃ u, Generated left (rightPort k t) (bin.label 0) u ∧
      u ≠ bin.label 0 ∧ labelAt 0 u := by
  let u := bin.fork (bin.layer k t) bin.atom
  have pair : Generated left (rightPort k t) (bin.label 0) u := by
    apply GeneratedF.generated
    simp only [u,Ops.label,bin]
    apply GeneratedF.node
    intro i
    split
    · exact .slot ()
    · exact .node _ _ _ (fun j => nomatch j)
  have ne : u ≠ bin.label 0 := by
    intro e
    exact atom_ne _ _ (fork_inj e).1.symm
  exact ⟨u,pair,ne,(label_sync (safe _ _) pair 0).mp ((label_iff _ _).mpr rfl)⟩

/-- Dropping one fork from the pair encoding makes a whole pair
    interchangeable with an atom. A guarded pair cannot be so erased. -/
theorem guard_needed (k : Nat) (t : B) :
    Generated left (rightPort k t) bin.atom
      (bin.fork (bin.fork bin.atom bin.atom) (bin.pair (bin.label k) t)) ∧
    ∀ x y, ¬ Generated left (rightPort k t) bin.atom (bin.pair x y) := by
  refine ⟨(GeneratedF.slot ()).generated,?_⟩
  intro x y g
  rcases split_sync (safe k t) g with h | ⟨_,_,_,_,h,_⟩
  · simp at h
  · simp at h

end JCA.BinaryCode.Controls
