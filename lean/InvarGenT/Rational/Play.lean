import InvarGenT.Rational.Mapped

namespace InvarGenT.Rational

/-- For a signature without number fields the type domains coincide.
    Keep the identity on all those types throughout the argument. -/
structure Play {S : Signature} {A B : Axis} (d b : Nat)
    (T : Roots S A B) (ps : Pairs A B) : Prop extends Frame d b T ps where
  plain : S.plain → Preserves (fun _ => B.cast 0) T

namespace Play
variable {S : Signature} {A B : Axis} {d b k m : Nat}
  {T : Roots S A B} {ps : Pairs A B}

theorem empty (S : Signature) (A B : Axis) (d b : Nat) :
    Play d b ([] : Roots S A B) [] :=
  ⟨Frame.empty _ _ _ _ _,by simp [Preserves]⟩

theorem symm (h : Play d b T ps) : Play d b (T.map Prod.swap) (ps.map Prod.swap) := by
  refine ⟨h.toFrame.symm,?_⟩
  intro plain y x mem
  obtain ⟨⟨t,u⟩,pair,eq⟩ := List.mem_map.mp mem
  cases eq
  change t = Tree.map (A := B) (fun _ => A.cast 0) u
  rw [h.plain plain pair]
  exact (Tree.plain_inverse plain (B := B) _ _ t).symm

theorem weaken (h : Play d b T ps) (depth : k ≤ d) (budget : m ≤ b) : Play k m T ps :=
  ⟨h.toFrame.weaken depth budget,h.plain⟩

theorem add_number (h : Play d (Linear.grow b) T ps) (x : A.V) :
    ∃ y : B.V, Play d b T ((x,y) :: ps) := by
  obtain ⟨y,f⟩ := h.toFrame.add_number x
  exact ⟨y,f,h.plain⟩

private theorem of_plain (plain : S.plain) (id : Preserves (fun _ => B.cast 0) T)
    (p : Parallel b ps) (d : Nat) : Play d b T ps := by
  refine ⟨Preserves.frame id ?_ ?_,fun _ => id⟩
  · intro x y eq
    have back := congrArg (Tree.map (S := S) (A := B) (B := A) (fun _ => A.cast 0)) eq
    rwa [Tree.plain_inverse plain,Tree.plain_inverse plain] at back
  · intro r s pairs
    apply p
    intro i
    rcases pairs i with hit | zero
    · rcases List.mem_append.mp hit with var | tag
      · exact .inl var
      · obtain ⟨⟨x,y⟩,_,lab⟩ := List.mem_flatMap.mp tag
        obtain ⟨j,_,eq⟩ := List.mem_map.mp lab
        exact .inr ⟨(congrArg Prod.fst eq).symm.trans (Tree.plain_field plain x j),
          (congrArg Prod.snd eq).symm.trans (Tree.plain_field plain y j)⟩
    · exact .inr zero

theorem add_tree (h : Play (S.observe d) (S.prepare d b) T ps) (x : Tree S A) :
    ∃ y : Tree S B, Play d b ((x,y) :: T) ps := by
  by_cases plain : S.plain
  · let y := Tree.map (B := B) (fun _ => B.cast 0) x
    refine ⟨y,of_plain plain ?_ ?_ d⟩
    · intro u v mem
      rcases List.mem_cons.mp mem with eq|m
      · cases eq; rfl
      · exact h.plain plain m
    · have le : b ≤ S.prepare d b :=
        Nat.le_trans (Nat.le_max_right 6 b) (Parallel.need_mono (max 6 b) (Nat.zero_le _))
      exact h.tests.restrict le (fun _ m => List.mem_append_left _ m)
  · have numeric : ∃ k, 0 < S.fields k := by
      apply Classical.byContradiction
      intro no
      exact plain (fun k => Nat.eq_zero_of_not_pos (fun pos => no ⟨k,pos⟩))
    obtain ⟨y,f⟩ := Frame.add_tree numeric h.toFrame x
    exact ⟨y,f,fun bad => (plain bad).elim⟩

end Play
end InvarGenT.Rational
