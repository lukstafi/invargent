import JCA.Designated.Top

namespace JCA.Designated.Clauses
open Pattern Certificate

abbrev Literal (m : Nat) := Fin m × Bool
abbrev Query (m q : Nat) := Literal m ⊕ Fin q
abbrev Formula (m q : Nat) := Fin q → List (Literal m)

variable {m q : Nat}

def target : Query m q → Bool
  | .inl l => l.2
  | .inr _ => true

def access (F : Formula m q) : Query m q → Literal m → Prop
  | .inl l, j => j.1 = l.1
  | .inr c, j => j ∈ F c

def Satisfiable (F : Formula m q) :=
  ∃ v : Fin m → Bool, ∀ c, ∃ l ∈ F c, v l.1 = l.2

/-- A query for each sign of each variable forces the two moves to
    supply distinct input letters. A clause can only request true. -/
theorem extract {X : Type} (F : Formula m q) (input : Bool → X)
    (diff : input false ≠ input true) (G : Literal m → X)
    (hits : ∀ r, ∃ j, access F r j ∧ G j = input (target r)) : Satisfiable F := by
  classical
  let v := fun i => decide (G (i,true) = input true)
  have neg (i) : G (i,false) = input true → G (i,true) ≠ input true := by
    obtain ⟨⟨j,b⟩,same,h⟩ := hits (.inl (i,false))
    change j = i at same
    subst j
    intro left right
    cases b
    · exact diff (h.symm.trans left)
    · exact diff (h.symm.trans right)
  refine ⟨v,fun c => ?_⟩
  obtain ⟨⟨i,b⟩,mem,hit⟩ := hits (.inr c)
  refine ⟨(i,b),mem,?_⟩
  cases b
  · exact decide_eq_false (neg i hit)
  · exact decide_eq_true hit

theorem select {F : Formula m q} (sat : Satisfiable F) :
    ∃ (truth : Literal m → Bool) (pick : Query m q → Literal m),
      ∀ r, access F r (pick r) ∧ truth (pick r) = target r := by
  obtain ⟨v,ok⟩ := sat
  let truth := fun l : Literal m => decide (v l.1 = l.2)
  have each (r) : ∃ l, access F r l ∧ truth l = target r := by
    cases r with
    | inl l =>
      obtain ⟨i,b⟩ := l
      cases b
      · exact ⟨(i,!(v i)),rfl,decide_eq_false (by cases v i <;> simp)⟩
      · exact ⟨(i,v i),rfl,decide_eq_true rfl⟩
    | inr c =>
      obtain ⟨l,h,e⟩ := ok c
      exact ⟨l,h,decide_eq_true e⟩
  exact ⟨truth,fun r => (each r).choose,fun r => (each r).choose_spec⟩

end JCA.Designated.Clauses
