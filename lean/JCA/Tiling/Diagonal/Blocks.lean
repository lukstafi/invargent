import JCA.Tiling.Diagonal.Grid

namespace JCA.Tiling.Diagonal
open Torus

/-- The receiving end of the vertical wraparound comparison is row zero. -/
def carry : (n : Nat) → Carry n
  | 0 => .wrap
  | n+1 => .more (carry n)

def row (n : Nat) : Request n 0 := .edge true (carry n) true

theorem row_path (n : Nat) : (row n).path = address n 0 := by
  induction n <;> simp_all [row,carry,Request.path,Carry.path,address,List.replicate_succ]

/-- We use width n+1 so there are at least two columns. A block B(x,d)
    is blank except for x at its first address. The two halves of row
    zero separate the even and odd columns. -/
inductive Extra (n : Nat) : Expr (n+1) 0 Tile → Expr (n+1) 0 Tile → Prop where
  | basic {p q} : Fact (n+1) domino p q → Extra n p q
  | leaf (x : Tile) : Extra n (name (.block x 0)) (.label (.inr (Fin.last _,x)))
  | grow (x : Tile) (j : Fin (n+1)) : Extra n (name (.block x j.succ))
      (.fork (name (.block x j.castSucc)) (name (.block blank j.castSucc)))
  | attach : Extra n (name (final (row (n+1))))
      (.fork (name (.block (head false) (Fin.last n).castSucc))
             (name (.block (head true) (Fin.last n).castSucc)))

abbrev NetworkAt (n : Nat) := net (n+1) domino
abbrev Values (n : Nat) := (NetworkAt n).Values (Extra n)

variable (n : Nat)

theorem row_screen (t : Contents (n+1) 0 Tile) :
    screen (n+1) domino t (final (row (n+1))) =
      (NetworkAt n).tiles (Fin.last _) (n+1) (t (final (row (n+1)))) := by
  have len : (row (n+1)).path.length = n+1 := by simp [row_path]
  change (NetworkAt n).tiles (Fin.last _) (n+1+(n+1)-(row (n+1)).path.length) _ = _
  rw [len,Nat.add_sub_cancel]

theorem grow_iff (t : Contents (n+1) 0 Tile) (x : Tile) (j : Fin (n+1)) :
    screen (n+1) domino t (.block x j.succ) =
      .fork (screen (n+1) domino t (.block x j.castSucc))
        (screen (n+1) domino t (.block blank j.castSucc)) ↔
    ∀ (b : Bool) (p : Bits), p.length = j.val →
      t (.block x j.succ) (b::p) = t (.block (if b then blank else x) j.castSucc) p :=
  divided (n+1) domino (Fin.last _) _ j.val rfl (t (.block x j.succ))
    (fun b => t (.block (if b then blank else x) j.castSucc))

theorem attach_iff (t : Contents (n+1) 0 Tile) :
    screen (n+1) domino t (final (row (n+1))) =
      .fork (screen (n+1) domino t (.block (head false) (Fin.last n).castSucc))
        (screen (n+1) domino t (.block (head true) (Fin.last n).castSucc)) ↔
    ∀ (b : Bool) (p : Bits), p.length = n →
      t (final (row (n+1))) (b::p) = t (.block (head b) (Fin.last n).castSucc) p := by
  rw [row_screen]
  exact divided (n+1) domino (Fin.last _) _ n rfl (t (final (row (n+1))))
    (fun b => t (.block (head b) (Fin.last n).castSucc))

variable {n}

def base (W : Values n) : Witness (n+1) domino where
  src := W.src
  tgt := W.tgt
  legal := W.legal
  maps := W.maps
  facts p q h := W.facts p q (.basic h)

theorem block (W : Values n) (x : Tile) (j : Fin (n+1+1)) (p : Bits) (len : p.length = j.val) :
    W.tgt (.block x j) p = mark x p := by
  obtain ⟨j,lt⟩ := j
  change p.length = j at len
  induction j generalizing x p with
  | zero =>
    have eq : p = [] := List.eq_nil_of_length_eq_zero len
    subst p
    have h := W.facts _ _ (.leaf x)
    change TwoObservations.Tree.label
        (Net.Input.raw (N := NetworkAt n) (.target (Fin.last _) (W.tgt (.block x 0) []))) =
      .label (.raw (.target (Fin.last _) x)) at h
    simpa using h
  | succ j ih =>
    let i : Fin (n+1) := ⟨j,by omega⟩
    cases p with
    | nil => contradiction
    | cons b p =>
      have size := Nat.succ.inj len
      have h := (grow_iff n W.tgt x i).mp (W.facts _ _ (.grow x i)) b p size
      refine h.trans ?_
      have earlier := ih (if b then blank else x) p (by omega) size
      cases b <;> simpa using earlier

theorem first_row (W : Values n) (x : Bits) (len : x.length = n+1) :
    boards (base W) 0 (x++address (n+1) 0) = line x (address (n+1) 0) := by
  have ok := recover (base W)
  have rot := ok.rotated (address (n+1) 0) x (Fin.last _) (by simp) (by simp [len])
  rw [← rot]
  have glue := (holds_iff (n+1) domino W.tgt).mp (base W).facts
  have path := glue.final (row (n+1)) x (by simp [row_path,len])
  rw [row_path] at path
  refine path.symm.trans ?_
  cases x with
  | nil => contradiction
  | cons b p =>
    have plen := Nat.succ.inj len
    exact ((attach_iff n W.tgt).mp (W.facts _ _ .attach) b p plen).trans
      ((block W (head b) (Fin.last n).castSucc p plen).trans (initial b p plen).symm)

theorem forced (W : Values n) (x y : Bits) (lx : x.length = n+1) (ly : y.length = n+1) :
    (W.tgt (.board 0) (x++y)).1 = decide (x = y) :=
  diagonal (recover (base W)).tiled (first_row W) x y lx ly

end JCA.Tiling.Diagonal
