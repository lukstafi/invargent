import JCA.Turing.Machine

namespace JCA.Turing.Window

variable {Q A : Type} {b : A} {x : Window Q A} {p : Point Q A}

theorem cell_tail (b : A) (s : List A) (n : Nat) :
    cell b s.tail n = cell b s (n+1) := by
  cases s <;> simp [cell]

theorem cell_cons (b a : A) (s : List A) (n : Nat) :
    cell b (a::s) (n+1) = cell b s n := by
  simp [cell]

theorem Matches.scanned (h : Matches b x p) : top b x.right = p.tape p.head := by
  simpa [top] using h.right 0

theorem Matches.move (h : Matches b x p) (q : Q) (a : A) (d : Dir) :
    Matches b (x.move b q a d) (p.move q a d) := by
  cases d
  · refine ⟨rfl,fun n => ?_,fun n => ?_⟩
    · simp only [Window.move,Point.move,Dir.shift,cell_tail,h.left]
      rw [if_neg (by omega)]
      congr 1
      omega
    · cases n with
      | zero =>
        change cell b x.left 0 = (p.move q a .left).tape _
        simp [h.left,Point.move,Dir.shift,show p.head + -1 = p.head - 1 by omega,
          show p.head - 1 ≠ p.head by omega]
      | succ n =>
        cases n with
        | zero => simp [Window.move,Point.move,Dir.shift,cell,
            show p.head + -1 + 1 = p.head by omega]
        | succ n =>
          simp only [Window.move,Point.move,Dir.shift,cell_cons,cell_tail,h.right]
          rw [if_neg (by omega)]
          congr 1
          omega
  · refine ⟨rfl,fun n => ?_,fun n => ?_⟩
    · simp only [Window.move,Point.move,Dir.shift,h.left]
      rw [if_neg (by omega)]
      simp
    · cases n with
      | zero => simp [Window.move,Point.move,Dir.shift,cell]
      | succ n =>
        simp only [Window.move,Point.move,Dir.shift,cell_cons,cell_tail,h.right]
        rw [if_neg (by omega)]
        simp
  · refine ⟨rfl,fun n => ?_,fun n => ?_⟩
    · cases n with
      | zero => simp [Window.move,Point.move,Dir.shift,cell]
      | succ n =>
        simp only [Window.move,Point.move,Dir.shift,cell_cons,h.left]
        rw [if_neg (by omega)]
        congr 1
        omega
    · simp only [Window.move,Point.move,Dir.shift,cell_tail,h.right]
      rw [if_neg (by omega)]
      congr 1
      omega

variable (M : Machine Q A)

theorem matches_input (w : List A) : Matches M.blank (initial M w) (M.input w) := by
  refine ⟨rfl,fun n => ?_,fun n => ?_⟩
  · simp only [initial,Machine.input]
    rw [if_pos (by omega)]
    simp [cell]
  · simp [initial,Machine.input,cell,show ¬(n:Int) < 0 by omega]

theorem read_eq (h : Matches M.blank x p) :
    read M x = M.next p.state (p.tape p.head) := by rw [read,h.state,h.scanned]

theorem simulation (h : Matches M.blank x p) :
    Finishes M x ↔ M.Terminates p := by
  constructor
  · intro done
    induction done generalizing p with
    | halt no => exact .halt ((read_eq M h).symm.trans no)
    | step yes _ ih => exact .step ((read_eq M h).symm.trans yes) (ih (h.move _ _ _))
  · intro done
    induction done generalizing x with
    | halt no => exact .halt ((read_eq M h).trans no)
    | step yes _ ih => exact .step ((read_eq M h).trans yes) (ih (h.move _ _ _))

theorem input_iff (w : List A) : Finishes M (initial M w) ↔ M.Halts w :=
  simulation M (matches_input M w)

end JCA.Turing.Window
