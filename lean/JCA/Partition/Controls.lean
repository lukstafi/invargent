import JCA.Partition.Branching

namespace JCA.Partition.Controls

def yes : Instance where
  groups := 2
  capacity := 15
  items := 6
  weight i := 4 + i.val % 3
  positive _ := by omega
  total := by decide

def no : Instance where
  groups := 2
  capacity := 15
  items := 6
  weight i := if i.val < 3 then 4 else 6
  positive _ := by split <;> decide
  total := by decide

theorem inputs_valid : yes.Three ∧ no.Three := by
  constructor
  · constructor
    · decide
    · intro i
      change 15 < 4 * (4 + i.val % 3) ∧ 2 * (4 + i.val % 3) < 15
      omega
  · constructor
    · decide
    · intro i
      change 15 < 4 * (if i.val < 3 then 4 else 6) ∧ 2 * (if i.val < 3 then 4 else 6) < 15
      split <;> decide

def byTriple (i : yes.Item) : yes.Group := if i.val < 3 then ⟨0,by decide⟩ else ⟨1,by decide⟩

theorem split_yes : yes.Balanced byTriple := by
  intro j
  have h : j.val < 2 := j.isLt
  rcases (show j = ⟨0,by decide⟩ ∨ j = ⟨1,by decide⟩ by
    simp only [Fin.ext_iff]; omega) with rfl | rfl <;> decide

theorem unsplit : ¬ no.Feasible := by
  have even (xs : List no.Item) : (xs.map no.weight).sum % 2 = 0 := by
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      rw [List.map_cons,List.sum_cons]
      change ((if i.val < 3 then 4 else 6) + (xs.map no.weight).sum) % 2 = 0
      split <;> omega
  rintro ⟨f,balanced⟩
  let j : no.Group := ⟨0,by decide⟩
  have odd : ((no.members f j).map no.weight).sum = 15 := balanced j
  have contradiction := even (no.members f j)
  rw [odd] at contradiction
  contradiction

/-- Both examples have six items of total weight 30 and two bins.
    Every group must have weight 15, impossible with even weights. -/
theorem difference {S : Type} {rank : S → Nat} (A : Alphabet rank) :
    yes.Target rank ∧ (no.Target rank ↔ ∃ g, 2 ≤ rank g) := by
  refine ⟨Instance.forward A ⟨_,split_yes⟩,?_⟩
  rw [Instance.classify A,or_iff_right unsplit]

def arity (k : Nat) (s : Bool) := if s then k else 0

def alpha (k : Nat) : Alphabet (arity k) :=
  ⟨.node false (fun i => nomatch i),false,true,by decide⟩

/-- No symbols are written. Allowing a binary symbol in the answer
    nevertheless changes existence for the second input. -/
theorem boundary :
    yes.Target (arity 0) ∧ ¬ no.Target (arity 0) ∧
    yes.Target (arity 1) ∧ ¬ no.Target (arity 1) ∧ no.Target (arity 2) := by
  refine ⟨(difference (alpha 0)).1,?_,(difference (alpha 1)).1,?_,
    (difference (alpha 2)).2.mpr ⟨true,by decide⟩⟩
  · intro h
    obtain ⟨g,hg⟩ := (difference (alpha 0)).2.mp h
    cases g <;> contradiction
  · intro h
    obtain ⟨g,hg⟩ := (difference (alpha 1)).2.mp h
    cases g <;> contradiction

theorem shape (k : Nat) :
    no.width = 68 ∧ (no.D (arity k)).length = 30 ∧ (no.C (arity k)).length = 30 := by
  obtain ⟨eq,l,r⟩ := no.size (arity k)
  rw [eq,l,r]
  decide

end JCA.Partition.Controls
