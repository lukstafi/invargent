import JCA.Terms

namespace JCA.Designated.Tracks

abbrev Index := Fin 17
abbrev Shade := Bool × Index

def delta : Fin 3 → Index := fun j => if j = 0 then 3 else if j = 1 then 7 else 8
def other : Fin 3 → Index := fun j => if j = 0 then 0 else if j = 1 then 2 else 5

def inc (i : Index) := i + 1

/-- Compare three tracks from the previous instant to a single new
    track, or three growth tracks to a single simulation track. -/
inductive Arc
  | time (phase : Bool)
  | copy
  deriving DecidableEq

def fromTrack : Arc → Index → Fin 3 → Shade
  | .time p, i, j => (p,i + delta j)
  | .copy, i, j => (false,i + other j)

def into : Arc → Index → Shade
  | .time p, i => (p,i)
  | .copy, i => (true,i)

def step (c d : Shade) : Bool :=
  (c.1 == d.1) && (c.2 == d.2 + 3 || c.2 == d.2 + 7 || c.2 == d.2 + 8)

def wire (c d : Shade) : Bool :=
  !c.1 && d.1 && (c.2 == d.2 || c.2 == d.2 + 2 || c.2 == d.2 + 5)

def adj (c d : Shade) : Bool :=
  c == d || step c d || step d c || wire c d || wire d c ||
    (c.1 == d.1 && (c.2 == inc d.2 || d.2 == inc c.2))

theorem refl (c) : adj c c := by simp [adj]

theorem symm {c d} (h : adj c d) : adj d c := by
  simp only [adj,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at *
  rcases h with (((((eq|l)|r)|u)|v)|⟨same,h⟩)
  · exact .inl (.inl (.inl (.inl (.inl eq.symm))))
  · exact .inl (.inl (.inl (.inr l)))
  · exact .inl (.inl (.inl (.inl (.inr r))))
  · exact .inl (.inr u)
  · exact .inl (.inl (.inr v))
  · exact .inr ⟨same.symm,h.symm⟩

theorem horizontal (p) (i) : adj (p,i) (p,inc i) := by simp [adj]

theorem directed : ∀ p i j, step (fromTrack (.time p) i j) (p,i) := by
  decide

theorem copy : ∀ i j, wire (fromTrack .copy i j) (true,i) := by decide

theorem next : ∀ p i, ¬ step (p,i) (p,inc i) ∧ ¬ step (p,inc i) (p,i) := by decide

theorem forward : ∀ p i j, ¬ step (p,i) (fromTrack (.time p) i j) := by decide

set_option maxHeartbeats 2000000 in
theorem time_rigid :
    ∀ p i q x, (∀ j, adj (fromTrack (.time p) i j) (q,x)) → (q,x) = (p,i) := by
  decide

set_option maxHeartbeats 2000000 in
theorem copy_rigid :
    ∀ i q x, (∀ j, adj (fromTrack .copy i j) (q,x)) → (q,x) = (true,i) := by
  decide

theorem rigid (r : Arc) (i) (c : Shade) (h : ∀ j, adj (fromTrack r i j) c) :
    c = into r i := by
  cases r with
  | time => exact time_rigid _ _ _ _ h
  | copy => exact copy_rigid _ _ _ h

theorem exhaust : ∀ p (i : Index), ∃ k, fromTrack (.time p) k 0 = (p,i) := by
  intro p i
  refine ⟨i - 3,?_⟩
  revert p i
  decide

end JCA.Designated.Tracks
