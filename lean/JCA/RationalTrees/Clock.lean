import JCA.RationalTrees.Relation

namespace JCA.RationalTrees
variable {X : Type} {m u : Monitor X} {b c : Bool} {i j k : Idx}
    {x : T X} {tr : Monitor X → Trace X} {h d : Nat}

theorem time_inj (e : time m b i h = time u c j d) :
    m = u ∧ b = c ∧ i = j ∧ h = d := by
  induction h generalizing d with
  | zero =>
    cases d with
    | zero =>
      have f := headEq e
      simpa [time,zero] using f
    | succ => cases headEq e
  | succ h ih =>
    cases d with
    | zero => cases headEq e
    | succ d =>
      obtain ⟨rfl,rfl,rfl,rfl⟩ := ih (tick_inj e)
      exact ⟨rfl,rfl,rfl,rfl⟩

/-- Forward edges increment. Backward edges preserve the clock. -/
def advance (i j : Idx) (h d : Nat) :=
  (up i j ∧ d = h + 1) ∨ (down i j ∧ d = h)

def moves (b : Bool) (i j : Idx) (h d : Nat) :=
  if b then advance j i d h else advance i j h d

theorem moves.next (e : moves b i j h d) : next b i j := by
  cases b <;> simp only [next,moves,advance,near,if_true,Bool.false_eq_true,if_false] at *
  all_goals exact e.imp And.left And.left

theorem moves.succ (e : moves b i j h d) : moves b i j (h+1) (d+1) := by
  cases b <;> simp only [moves,advance,if_true,Bool.false_eq_true,if_false] at * <;> rcases e with a|a
  all_goals first | exact .inl ⟨a.1,congrArg Nat.succ a.2⟩ | exact .inr ⟨a.1,congrArg Nat.succ a.2⟩

def Reading (m : Monitor X) (b : Bool) (i : Idx) (h : Nat) (x : T X) :=
  x = time m b i h ∨ ∃ j d, moves b i j h d ∧ x = time m (!b) j d

theorem Reading.tick {y : T X} (r : Reading m b i h y) :
    Reading m b i (h+1) (RationalTrees.tick y) := by
  rcases r with rfl | ⟨j,d,valid,rfl⟩
  · exact .inl rfl
  · exact .inr ⟨j,d+1,valid.succ,rfl⟩

theorem no_atom_time : ¬ HasAtom (time m b i h) := by
  intro atTime
  have root {u : T X} (a : HasAtom u) :
      u.val [] = some .atom ∨ u.val [] = some .fork := by
    cases a with
    | atom => exact .inl rfl
    | _ => exact .inr rfl
  cases h <;> rcases root atTime with e|e <;> cases e

private theorem time_head (m : Monitor X) (b : Bool) (i : Idx) (h : Nat) :
    (time m b i h).val [] = some (.clock m b i) ∨
      (time m b i h).val [] = some .tick := by
  cases h
  · exact .inl rfl
  · exact .inr rfl

theorem matched_time (rel : Matched tr (time m b i h) x) : Reading m b i h x := by
  rcases rel with old | ⟨u,p,forward|back⟩
  · exact (no_atom_time old.1).elim
  · obtain ⟨e,rfl⟩ := Prod.mk.inj forward
    cases p with
    | clock a j adj =>
      have ex := time_inj (d := 0) (u := u) (c := false) (j := a) e
      obtain ⟨rfl,rfl,rfl,rfl⟩ := ex
      right
      simp only [localPair]
      split
      · rename_i up
        exact ⟨j,1,Or.inl ⟨up,rfl⟩,rfl⟩
      · rename_i nu
        exact ⟨j,0,Or.inr ⟨Or.resolve_left adj nu,rfl⟩,rfl⟩
    | _ =>
      have rt := time_head m b i h
      rw [e] at rt
      rcases rt with t|t <;> cases t
  · obtain ⟨rfl,e⟩ := Prod.mk.inj back
    cases p with
    | clock a j adj =>
      simp only [localPair] at e ⊢
      split at e
      · rename_i up
        obtain ⟨rfl,rfl,rfl,rfl⟩ := time_inj (d := 1) (u := u) (c := true) (j := j) e
        exact .inr ⟨a,0,Or.inl ⟨up,rfl⟩,rfl⟩
      · rename_i nu
        obtain ⟨rfl,rfl,rfl,rfl⟩ := time_inj (d := 0) (u := u) (c := true) (j := j) e
        exact .inr ⟨a,0,Or.inr ⟨Or.resolve_left adj nu,rfl⟩,rfl⟩
    | _ =>
      have rt := time_head m b i h
      rw [e] at rt
      rcases rt with t|t <;> cases t

theorem clock_step (rel : Related tr (time m b i h) x) : Reading m b i h x := by
  induction h generalizing x with
  | zero =>
    rcases rel.nullary rfl with slot | rfl
    · exact matched_time slot
    · exact .inl rfl
  | succ h ih =>
    rcases rel.node with slot | ⟨ys,rfl,each⟩
    · exact matched_time slot
    · rw [tick_eta]
      exact (ih (each ⟨0,by simp [arity]⟩)).tick

theorem clock_pair (ne : i ≠ k)
    (common : ∀ a, next b i a → next b k a → a = j)
    (expected : ∀ r, moves b i j h r → r = d)
    (left : Related tr (time m b i h) x) (right : Related tr (time m b k h) x) :
    x = time m (!b) j d := by
  rcases clock_step left with rfl | ⟨a,r,l,rfl⟩ <;>
    rcases clock_step right with eq | ⟨v,s,t,eq⟩
  · exact (ne (time_inj eq).2.2.1).elim
  · exact ((Bool.eq_not_self _).mp (time_inj eq).2.1).elim
  · exact ((Bool.not_eq_self _).mp (time_inj eq).2.1).elim
  · have same := (time_inj eq).2.2.1
    subst v
    obtain rfl := common a l.next t.next
    rw [expected r l]

end JCA.RationalTrees
