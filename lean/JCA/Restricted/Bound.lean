import JCA.Restricted.Synthesis

namespace JCA.Restricted
open Programs Pattern Thesis.Tuples
variable {S X H B : Type} {r : S → Nat}

private theorem split_sum (xs : List X) (f g : X → Nat) :
    sum xs (fun i => f i + g i) = sum xs f + sum xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [sum_cons,sum_cons,sum_cons,ih]; omega

private theorem use_once {xs ys : List X} (f : X → Nat) (nd : xs.Nodup)
    (sub : ∀ x ∈ xs, x ∈ ys) : sum xs f ≤ sum ys f := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨u,v,rfl⟩ := List.mem_iff_append.mp (sub x (.head _))
    obtain ⟨notin,rest⟩ := List.nodup_cons.mp nd
    have h : sum xs f ≤ sum (u ++ v) f := by
      apply ih rest
      intro y hy
      have ne : y ≠ x := fun e => notin (e ▸ hy)
      simpa [ne] using sub y (.tail _ hy)
    rw [sum_append] at h
    rw [sum_cons,sum_append,sum_cons]
    omega

theorem overlay_size [DecidableEq S] (a : Pattern r H) (b : Pattern r B) :
    size (overlay a b) ≤ size a + size b := by
  have cost {V : Type} (p : Pattern r V) : size (erase p) = size p := by
    induction p with
    | hole => rfl
    | node s args ih => simp only [erase] at *; simp only [sub,size,ih]
  induction a generalizing b with
  | hole => rw [overlay,cost]; omega
  | node s p ih =>
    cases b with
    | hole => rw [overlay,cost]; omega
    | node t q =>
      rw [overlay]
      split
      · rename_i eq
        subst t
        have le := sum_mono (xs := Certificate.names (r s)) (f := fun i => size (overlay (p i) (q i)))
          (g := fun i => size (p i) + size (q i)) (fun i _ => ih i _)
        rw [split_sum] at le
        simp only [Maximal.sum_names] at le
        dsimp only
        rw [size,size,size]
        omega
      · rw [cost]; omega

theorem cut_size {q : Pattern r H} {m : Pattern r B} (cut : Cut q m) :
    size q ≤ size m := by
  induction cut with
  | leaf => exact size_pos _
  | node s _ ih =>
    rw [size,size,Nat.succ_le_succ_iff,← Maximal.sum_names,← Maximal.sum_names]
    exact sum_mono fun i _ => ih i

variable (P : Program r X)

theorem old_size (p : Pattern r H) : size (P.extend.term p) = size p := by
  induction p with
  | hole => rfl
  | node s args ih =>
    simp only [Program.extend,Branching.Frames.term,sub,size] at *
    simp only [ih]
    rfl

def written (i : Bool) := nodes P.xs.items (P.K i) + nodes (P.beta i).items (P.U i)

theorem good_size (lin : Independent P) (i : Bool) :
    nodes P.xs.items (good P i) ≤ written P i := by
  rw [written]
  change nodes _ (fun x => (intro P i x).sub (use P i)) ≤ _
  rw [nodes_sub]
  apply Nat.add_le_add
  · exact sum_mono (fun x _ => Nat.le_of_eq (old_size P _))
  · apply Nat.le_trans (use_once (ys := (P.beta i).items) _ (lin i).1
      (fun _ _ => (P.beta i).complete _))
    exact sum_mono fun y _ => by rw [cost,use,old_size]; omega

/-- Count every constructor and parameter occurrence. Even on
    unbounded-depth inputs one live scheme has at most as many index
    nodes as the declarations themselves. -/
theorem small [DecidableEq S] (lin : Independent P) {Q : X → P.Term H} (ok : Accept P Q) :
    ∃ R : X → P.Term (Option H), Accept P R ∧
      nodes P.xs.items R ≤ written P false + written P true := by
  obtain ⟨R,a,c⟩ := shorten P lin ok
  refine ⟨_,a,?_⟩
  apply Nat.le_trans _ (Nat.add_le_add (good_size P lin false) (good_size P lin true))
  unfold nodes
  rw [← split_sum]
  exact sum_mono fun x _ => Nat.le_trans (cut_size (c x)) (overlay_size _ _)

end JCA.Restricted
