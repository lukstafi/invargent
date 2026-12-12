import JCA.Designated.Binary

namespace JCA.Designated.Binary
open Pattern Certificate Clauses Frontier

variable {m q n : Nat} {F : Formula m q} {v : Fin m → Expr n} {r : Fin n}

def Available (F : Formula m q) (v : Fin m → Expr n) (r : Fin n) (p : Expr n) :=
  (¬ occurs r p) ∨ ∃ j l, l ∈ F j ∧ p = cell (hole r) v j l

theorem bare : ¬ Made (Available F v r) (hole r) := by
  intro m
  cases m with
  | leaf h =>
    rcases h with no | ⟨_,_,_,eq⟩
    · exact no rfl
    · cases eq

theorem supply {j : Fin q} (h : Made (Available F v r) (goal (hole r) j)) :
    ∃ l ∈ F j, payload v l = pair a b := by
  rcases made_pair h with available | ⟨left,_⟩
  · rcases available with no | ⟨i,l,mem,eq⟩
    · exact (no ((pair_occ ..).mpr (.inl rfl))).elim
    obtain ⟨same,ok⟩ := pair_inj (pair_inj eq).2
    cases Fin.ext (label_inj same)
    exact ⟨l,mem,ok.symm⟩
  · exact (bare left).elim

/-- A nonempty spine has a compound first child. No carrier can be a
    whole spine, and the forbidden bare input cannot be built separately. -/
theorem spine {xs : List (Fin q)}
    (h : Made (Available F v r) (seq (goal (hole r)) xs)) :
    ∀ j ∈ xs, ∃ l ∈ F j, payload v l = pair a b := by
  induction xs with
  | nil => simp
  | cons j js ih =>
    rw [seq] at h
    rcases made_pair h with available | ⟨left,right⟩
    · rcases available with no | ⟨i,l,_,eq⟩
      · exact (no ((pair_occ ..).mpr (.inl ((pair_occ ..).mpr (.inl rfl))))).elim
      · cases (pair_inj eq).1
    · intro i mem
      rcases List.mem_cons.mp mem with rfl | m
      · exact supply left
      · exact ih right _ m

theorem decode (h : Made (Available F v r) (seq (goal (hole r)) (names q))) :
    Satisfiable F := by
  classical
  refine ⟨fun i => decide (v i = a),?_⟩
  intro j
  obtain ⟨⟨i,sign⟩,mem,eq⟩ := spine h j (mem_names j)
  refine ⟨(i,sign),mem,?_⟩
  cases sign
  · have yes : v i = b := (pair_inj eq).2
    exact decide_eq_false (fun e => different (e.symm.trans yes))
  · exact decide_eq_true (pair_inj eq).1

def assignment (truth : Fin m → Bool) (i : Fin m) : Expr n := if truth i then a else b

theorem satisfy (truth : Fin m → Bool) (j : Fin q) (l : Literal m) (tag : Expr n)
    (sat : truth l.1 = l.2) : cell tag (assignment truth) j l = goal tag j := by
  cases e : l.2 <;> simp [cell,goal,payload,assignment,sat,e]

end JCA.Designated.Binary
