import JCA.Designated.Catalogue

namespace JCA.Designated.Tracks

variable {S X : Type} {rank : S → Nat} {R : Rules rank}
    {x y : Tree rank}

/-- Directed ground conversion, changing one child at a time. -/
inductive Path (R : Rules rank) : Tree rank → Tree rank → Prop
  | rule {x y} : R x y → Path R x y
  | same (x) : Path R x x
  | trans {x y z} : Path R x y → Path R y z → Path R x z
  | inside {g : S} {xs ys : Fin (rank g) → Tree rank} (i : Fin (rank g)) :
    (∀ j, j ≠ i → xs j = ys j) → Path R (xs i) (ys i) →
    Path R (.node g xs) (.node g ys)

theorem children {g : S} {xs ys : Fin (rank g) → Tree rank}
    (h : ∀ i, Path R (xs i) (ys i)) : Path R (.node g xs) (.node g ys) := by
  let f (k : Nat) (i : Fin (rank g)) := if i.val < k then ys i else xs i
  have progress (k : Nat) (le : k ≤ rank g) : Path R (.node g xs) (.node g (f k)) := by
    induction k with
    | zero =>
      have e : f 0 = xs := by funext i; simp [f]
      rw [e]
      exact .same _
    | succ k ih =>
      apply Path.trans (ih (by omega))
      apply Path.inside ⟨k,le⟩
      · intro j ne
        have bad : j.val ≠ k := fun e => ne (Fin.ext e)
        simp only [f]
        split <;> split <;> first | rfl | omega
      · simp only [f,Nat.lt_irrefl,if_false,Nat.lt_succ_self,if_true]
        exact h _
  have e : f (rank g) = ys := by funext i; exact if_pos i.isLt
  exact e ▸ progress _ (Nat.le_refl _)

theorem path_step (h : Parallel R x y) : Path R x y := by
  induction h with
  | root a => exact .rule a
  | stay => exact .same _
  | children _ ih => exact children ih

theorem of_path (h : Path R x y) : Reach R x y := by
  induction h with
  | rule a => exact .next (.root a) (.done _)
  | same => exact .done _
  | trans _ _ a b => exact trans a b
  | @inside g xs ys i same _ ih =>
    have lift (u : Tree rank) (v : Tree rank) (w : Reach R u v) :
        ∀ a b : Fin (rank g) → Tree rank, a i = u → b i = v →
          (∀ j, j ≠ i → a j = b j) → Reach R (.node g a) (.node g b) := by
      induction w with
      | done =>
        intro a b e f eq
        have ab : a = b := funext fun j => by
          by_cases yes : j = i
          · subst j; exact e.trans f.symm
          · exact eq j yes
        rw [ab]
        exact .done _
      | @next u v z step _ ih =>
        intro a b e f eq
        let c := fun j => if j = i then v else a j
        refine .next (.children (y := c) ?_) (ih c b (if_pos rfl) f
          (fun j ne => (if_neg ne).trans (eq j ne)))
        intro j
        by_cases yes : j = i
        · subst j; simpa only [c,if_true,e] using step
        · rw [show c j = a j from if_neg yes]; exact .stay _
    exact lift _ _ ih xs ys rfl rfl same

theorem path_iff : Reach R x y ↔ Path R x y := by
  refine ⟨?_,of_path⟩
  intro h
  induction h with
  | done => exact .same _
  | next s _ ih => exact .trans (path_step s) ih

theorem reduction (root : Tree rank) (R : Rules rank) (u v : Pattern rank X) :
    Requests root R u v ↔ ∃ d, Path R (u.eval d) (v.eval d) := by
  simp only [requests_iff,path_iff]

end JCA.Designated.Tracks
