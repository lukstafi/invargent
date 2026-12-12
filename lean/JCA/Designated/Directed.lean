import JCA.Designated.Growth

namespace JCA.Designated.Tracks
open Raw

variable {S X : Type} {rank : S → Nat}

abbrev Value (rank : S → Nat) (X : Type) := Raw rank (Option X)
abbrev Data (rank : S → Nat) (X : Type) := X → Shade → Value rank X

def display (D : Data rank X) (c : Shade) : Pattern rank X → Value rank X
  | .hole x => D x c
  | .node g args => ctor g (ink c) (fun i => display D c (args i))

theorem display_paint {D : Data rank X} {d : X → Tree rank} {c : Shade}
    (pure : ∀ x, D x c = paint c (d x)) (s : Pattern rank X) :
    display D c s = paint c (s.eval d) := by
  induction s with
  | hole x => exact pure x
  | node g args ih =>
    rw [display,Pattern.eval,paint]
    exact congrArg _ (funext ih)

def endpoint (D : Data rank X) (t : Pattern rank X) : Option X → Shade → Value rank X
  | none, c => display D c t
  | some x, c => D x c

def table (root : Tree rank) (R : Rules rank) : Bool → Rules rank
  | false => grow root
  | true => R

theorem copy_data {R : Bool → Rules rank} {goal : Option X → Shade → Value rank X}
    {D : Shade → Value rank X} {x : Tree rank}
    (src : ∀ i, D (false,i) = paint (false,i) x)
    (wires : ∀ i j, Near R goal (D (fromTrack .copy i j)) (D (true,i))) (i) :
    D (true,i) = paint (true,i) x := by
  have edge (j) : Near R goal (paint (fromTrack .copy i j) x) (D (true,i)) := by
    have w := wires i j
    simp only [fromTrack,src] at w
    exact w
  obtain ⟨y,e⟩ := forced .copy i (t := D (true,i)) fun j => plain (edge j)
  have h := edge 0
  rw [e] at h
  have eq : x = y := (read h (by simp [step,fromTrack,into])).2 (by simp [step,fromTrack,into])
  rw [eq]
  exact e

variable (root : Tree rank) (R : Rules rank) (s t : Pattern rank X)

/-- The unknowns are raw data and explicit lists of raw terms.
    Comparisons are symmetric, including the ones between tracks.
    The right endpoints of the terminal edges can depend on the data. -/
def Test :=
  ∃ (D : Data rank X) (z : Option X → Row rank (Option X)),
    let N := Near (table root R) (endpoint D t)
    (∀ b, Horizontal (table root R) (endpoint D t) (z b)) ∧
    (∀ x, Vertical (table root R) (endpoint D t) false (some x) root (z (some x))) ∧
    (∀ x i j, N (D x (fromTrack .copy i j)) (D x (true,i))) ∧
    (∀ i j, let c := prev true i j
            N (cell none (ink c) (display D c s) (z none c.2)) (z none i))

theorem directed_iff :
    Test root R s t ↔ ∃ d, Reach R (s.eval d) (t.eval d) := by
  constructor
  · rintro ⟨D,z,h,g,w,last⟩
    have paintedData (x : X) : ∃ v, ∀ i, D x (true,i) = paint (true,i) v := by
      obtain ⟨v,_,e⟩ := recover_row (h (some x)) (g x)
      exact ⟨v,copy_data (D := D x) e (w x)⟩
    let d := fun x => (paintedData x).choose
    have eval (p : Pattern rank X) (i : Index) :
        display D (true,i) p = paint (true,i) (p.eval d) :=
      display_paint (d := d) (fun x => (paintedData x).choose_spec i) p
    have vertical : Vertical (table root R) (endpoint D t) true none (s.eval d) (z none) := by
      intro i j
      have a := last i j
      simp only [prev,fromTrack,eval] at a
      exact a
    obtain ⟨v,reach,done⟩ := recover_row (h none) vertical
    have e : t.eval d = v := (paint_inj ((eval t 0).symm.trans (done 0))).2
    exact ⟨d,e.symm ▸ reach⟩
  · rintro ⟨d,reach⟩
    let D : Data rank X := fun x c => paint c (d x)
    let G := endpoint D t
    let T := table root R
    have first (x) : Checks T G false (some x) root :=
      supply (growth root (d x)) (fun _ => rfl)
    have main : Checks T G true none (s.eval d) :=
      supply reach (fun _ => display_paint (d := d) (fun _ => rfl) t)
    obtain ⟨q,h,v⟩ := main
    let z : Option X → Row rank (Option X) := fun b => match b with
      | none => q
      | some x => (first x).choose
    refine ⟨D,z,?_,fun x => (first x).choose_spec.2,?_,?_⟩
    · rintro (_|x)
      · exact h
      · exact (first x).choose_spec.1
    · exact fun x i j => across (by simp [adj,copy i j]) _
    · intro i j
      dsimp only
      rw [display_paint (D := D) (d := d) (fun _ => rfl)]
      exact v i j

end JCA.Designated.Tracks
