import InvarGenT.Rational.Rebuild

namespace InvarGenT.Rational.Rebuild

variable {S : Signature} {A B : Axis} {r : Rebuild S A B}
  {x z : Tree S A} {y w : Tree S B}

theorem terminal_copy (ok : r.Correct) (miss : x ∉ r.nodes)
    (old : (x,y) ∈ r.old r.horizon) : r.run x = y := by
  have m : r.reuse x := ⟨y,old⟩
  rw [terminal_eq miss,terminal,dif_pos m]
  exact (ok.same (horizon_deep (Classical.choose_spec m)) (horizon_deep old)).mp rfl

theorem marked_field (ok : r.Correct) (m : x ∈ r.nodes) {i : Nat} (hi : i < S.bound) :
    (r.run x).field i ∈ r.points.map Prod.snd :=
  List.mem_map.mpr ⟨_,correct_field ok m hi,rfl⟩

theorem old_field (ok : r.Correct) {d : Nat} (le : d ≤ r.depth) (m : (x,y) ∈ r.old d)
    {i : Nat} (hi : i < S.bound) : y.field i ∈ r.points.map Prod.snd :=
  List.mem_map.mpr ⟨_,ok.labels _ (field_label (deep le m) hi),rfl⟩

/-- An old value reached near a root determines the entire newly
    constructed subtree, even when the same term is also marked. -/
theorem preserve (ok : r.Correct) {x : Tree S A} {y : Tree S B} {d : Nat}
    (m : (x,y) ∈ r.old d) (fuel : d + Tree.remaining r.nodes x ≤ r.horizon) :
    r.run x = y := by
  have le : d ≤ r.horizon := Nat.le_trans (Nat.le_add_right _ _) fuel
  have old := horizon_deep (r := r) (visible_mono le m)
  by_cases mark : x ∈ r.nodes
  · apply Tree.ext
    · exact (run_tag mark).trans (ok.tags old)
    · intro i hi
      rw [run_tag mark] at hi
      have h := Nat.lt_of_lt_of_le hi (S.fields_le _)
      exact (ok.equal (.inl (correct_field ok mark h))
        (.inl (ok.labels _ (field_label old h)))).mp rfl
    · intro i hi
      rw [run_tag mark] at hi
      rw [run_child mark]
      have drop := Tree.remaining_child mark hi
      exact preserve ok (child_visible m (Nat.lt_of_lt_of_le hi (S.args_le _))) (by omega)
  · exact terminal_copy ok mark (visible_mono le m)
termination_by x.depth
decreasing_by
  apply Tree.child_smaller
  rw [run_tag mark] at hi
  exact hi

/-- Conversely an accidental collision with an old value would already
    have been an equality on the source side. Here the extra depth beyond
    the copy horizon is essential. -/
theorem reflect (ok : r.Correct) {x z : Tree S A} {w : Tree S B} {d : Nat}
    (track : r.tracked x) (m : (z,w) ∈ r.old d)
    (fuel : d + Tree.remaining r.nodes x ≤ r.depth) (eq : r.run x = w) :
    x = z := by
  have le : d ≤ r.depth := Nat.le_trans (Nat.le_add_right _ _) fuel
  have old := deep le m
  by_cases mark : x ∈ r.nodes
  · apply Tree.ext
    · exact (run_tag mark).symm.trans ((congrArg Tree.tag eq).trans (ok.tags old).symm)
    · intro i hi
      have h := Nat.lt_of_lt_of_le hi (S.fields_le _)
      exact (ok.equal (.inl (correct_field ok mark h))
        (.inl (ok.labels _ (field_label old h)))).mpr (congrArg (Tree.field i) eq)
    · intro i hi
      have drop := Tree.remaining_child mark hi
      have eq' := congrArg (Tree.child i) eq
      rw [run_child mark] at eq'
      exact reflect ok (child_tracked mark hi)
        (child_visible m (Nat.lt_of_lt_of_le hi (S.args_le _))) (by omega) eq'
  · rw [terminal_eq mark] at eq
    rcases r.terminal_case x with copy|token
    · exact (ok.same (horizon_deep copy) old).mpr eq
    · apply False.elim
      have f := old_field ok le m r.live_bound
      rw [← eq,token,token_field] at f
      exact ok.unused _ (track.resolve_left mark) f
termination_by x.depth
decreasing_by exact Tree.child_smaller _ hi

end InvarGenT.Rational.Rebuild

namespace InvarGenT.Rational.Rebuild
variable {S : Signature} {A B : Axis} {r : Rebuild S A B}
  {x z : Tree S A}

private theorem from_token (ok : r.Correct) (xx : x ∈ frontier r.nodes) (tz : r.tracked z)
    (eq : r.token x = r.run z) : x = z := by
  have miss : (r.run z).field 0 ∉ r.points.map Prod.snd := by
    rw [← eq,token_field]
    exact ok.unused _ xx
  by_cases mz : z ∈ r.nodes
  · exact (miss (marked_field ok mz r.live_bound)).elim
  · rw [terminal_eq mz] at miss eq
    rcases r.terminal_case z with copy|token
    · exact (miss (old_field ok (Nat.le_add_right _ _) copy r.live_bound)).elim
    · rw [token] at eq
      have label := congrArg (Tree.field 0) eq
      rw [token_field,token_field] at label
      exact ok.unique _ xx _ (tz.resolve_left mz) label

private theorem from_terminal (ok : r.Correct) (tx : r.tracked x) (tz : r.tracked z)
    (miss : x ∉ r.nodes) (eq : r.run x = r.run z) : x = z := by
  rw [terminal_eq miss] at eq
  rcases r.terminal_case x with copy|token
  · exact (reflect ok tz copy (Nat.add_le_add_left (Tree.remaining_le _ _) _) eq.symm).symm
  · rw [token] at eq
    exact from_token ok (tx.resolve_left miss) tz eq

theorem injective (ok : r.Correct) {x z : Tree S A}
    (tx : r.tracked x) (tz : r.tracked z) (eq : r.run x = r.run z) : x = z := by
  by_cases mx : x ∈ r.nodes
  · by_cases mz : z ∈ r.nodes
    · have tags := (run_tag mx).symm.trans ((congrArg Tree.tag eq).trans (run_tag mz))
      apply Tree.ext tags
      · intro i hi
        have h := Nat.lt_of_lt_of_le hi (S.fields_le _)
        exact (ok.equal (.inl (correct_field ok mx h))
          (.inl (correct_field ok mz h))).mpr (congrArg (Tree.field i) eq)
      · intro i hi
        have e := congrArg (Tree.child i) eq
        rw [run_child mx,run_child mz] at e
        exact injective ok (child_tracked mx hi) (child_tracked mz (by rwa [← tags])) e
    · exact (from_terminal ok tz tx mz eq.symm).symm
  · exact from_terminal ok tx tz mx eq
termination_by x.depth
decreasing_by exact Tree.child_smaller _ hi

theorem walk_eq (r : Rebuild S A B) (d : Nat) (x : Tree S A)
    (all : marks d x = r.nodes) {p : List Nat} (m : p ∈ S.paths d) :
    (r.run x).walk p = r.run (x.walk p) := by
  induction p with
  | nil => rfl
  | cons i p ih =>
    have prev := (Signature.path_tail m).1
    have mx : x.walk p ∈ r.nodes := by rw [← all]; exact List.mem_map.mpr ⟨_,prev,rfl⟩
    rw [Tree.walk,ih prev,run_child mx]
    rfl

end InvarGenT.Rational.Rebuild
