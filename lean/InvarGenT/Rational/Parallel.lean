import InvarGenT.Rational.Budget

namespace InvarGenT.Rational
variable {A B : Axis}

/-- A list of paired values. A test may refer to any entry, many times
    and in any order. Zero is always available on both sides. -/
abbrev Pairs (A B : Axis) := List (A.V × B.V)

def Seen (ps : Pairs A B) (x : A.V) (y : B.V) :=
  (x,y) ∈ ps ∨ (x = A.cast 0 ∧ y = B.cast 0)

def Parallel (b : Nat) (ps : Pairs A B) :=
  ∀ (r : Nat → A.V) (s : Nat → B.V), (∀ i, Seen ps (r i) (s i)) →
  ∀ t : Linear, t.cost ≤ b → ∀ n, A.le (t.eval A r) (A.cast n) ↔ B.le (t.eval B s) (B.cast n)

namespace Parallel
variable {ps qs : Pairs A B} {b k : Nat}

theorem restrict (h : Parallel b ps) (small : k ≤ b)
    (subset : ∀ x ∈ qs, x ∈ ps) : Parallel k qs :=
  fun r s same t c n => h r s (fun i => (same i).imp_left (subset _))
    t (Nat.le_trans c small) n

theorem symm (h : Parallel b ps) : Parallel b (List.map Prod.swap ps) := by
  intro s r pairs t bound n
  apply Iff.symm
  apply h r s _ _ bound
  intro i
  rcases pairs i with pair|zero
  · obtain ⟨⟨x,y⟩,mem,hit⟩ := List.mem_map.mp pair
    change (y,x) = _ at hit
    cases hit
    exact .inl mem
  · exact .inr zero.symm

theorem cast_agree (A B : Axis) (b : Nat) : Parallel b ([] : Pairs A B) := by
  intro r s pairs t c n
  clear c
  have h (i : Nat) : r i = A.cast 0 ∧ s i = B.cast 0 := (pairs i).resolve_left (by simp)
  have zero (M : Axis) (ρ : Nat → M.V) (z : ∀ i, ρ i = M.cast 0) :
      t.eval M ρ = M.cast 0 := by
    induction t with
    | zero => rfl
    | var i => exact z i
    | plus s t ih jh => rw [Linear.eval,ih,jh,M.zero]
    | scale i t ih => rw [Linear.eval,ih,M.mul_cast,Int.mul_zero]
  rw [zero A r (fun i => (h i).1),zero B s (fun i => (h i).2),A.cast_le,B.cast_le]

private def tape (ps : Pairs A B) (n : Nat) :=
  (ps[n]?).getD (A.cast 0,B.cast 0)

private theorem tape_seen (ps : Pairs A B) (n : Nat) :
    Seen ps (tape ps n).1 (tape ps n).2 := by
  by_cases h : n < ps.length
  · apply Or.inl; simp [tape,h]; exact List.getElem_mem h
  · exact .inr (by simp [tape,List.getElem?_eq_none (Nat.le_of_not_gt h)])

private theorem tape_index {x : A.V} {y : B.V} (m : Seen ps x y) :
    ∃ n, n < ps.length+1 ∧ tape ps n = (x,y) := by
  rcases m with m|⟨rfl,rfl⟩
  · obtain ⟨i,h,eq⟩ := List.getElem_of_mem m
    exact ⟨i,by omega,by simp [tape,h,eq]⟩
  · exact ⟨ps.length,Nat.lt_succ_self _,by simp [tape,List.getElem?_eq_none (Nat.le_refl ps.length)]⟩

private theorem tape_complete
    (h : Linear.Agree A B (fun i => (tape ps i).1) (fun i => (tape ps i).2)
      (Linear.suite (ps.length+1) b)) : Parallel b ps := by
  intro r s pairs t small n
  let index := fun i => Classical.choose (tape_index (pairs i))
  have idx (i : Nat) : index i < ps.length+1 ∧ tape ps (index i) = (r i,s i) :=
    Classical.choose_spec (tape_index (pairs i))
  have c := h (t.rename index)
    (Linear.suite_mem (t.rename_width (fun i => (idx i).1)) (by rwa [t.rename_cost])) n
  have left : (fun i => (tape ps i).1) ∘ index = r :=
    funext (fun i => congrArg Prod.fst (idx i).2)
  have right : (fun i => (tape ps i).2) ∘ index = s :=
    funext (fun i => congrArg Prod.snd (idx i).2)
  rwa [Linear.rename_eval,Linear.rename_eval,left,right] at c

theorem extend (h : Parallel (Linear.grow b) ps) (x : A.V) :
    ∃ y : B.V, Parallel b ((x,y) :: ps) := by
  have matched : Linear.Agree A B (fun i => (tape ps i).1) (fun i => (tape ps i).2)
      (Linear.projected (Linear.suite (ps.length+2) b)) :=
    fun t m n => h _ _ (tape_seen ps) t
      (Linear.projected_cost (Linear.suite_cost _ _) _ m) n
  obtain ⟨y,hxy⟩ := matched.extend x
  refine ⟨y,tape_complete ?_⟩
  have left : (fun i => (tape ((x,y) :: ps) i).1) = push x (fun i => (tape ps i).1) := by
    funext i; cases i <;> rfl
  have right : (fun i => (tape ((x,y) :: ps) i).2) = push y (fun i => (tape ps i).2) := by
    funext i; cases i <;> rfl
  rw [left,right]
  exact hxy

end Parallel
end InvarGenT.Rational

namespace InvarGenT.Rational
namespace Parallel
variable {A B : Axis} {ps : Pairs A B} {b : Nat}

/-- Comparing two observed labels is a test of cost six. -/
theorem compare (h : Parallel b ps) (room : 6 ≤ b)
    {x y : A.V} {u v : B.V} (a : Seen ps x u) (c : Seen ps y v) :
    A.le x y ↔ B.le u v := by
  have paired (i : Nat) : Seen ps (push x (fun _ => y) i) (push u (fun _ => v) i) := by
    cases i
    · exact a
    · exact c
  have t := h _ _ paired (.plus (.var 0) (.scale (-1) (.var 1))) (Nat.le_trans (by decide) room) 0
  change A.le (A.add x (A.neg y)) (A.cast 0) ↔ B.le (B.add u (B.neg v)) (B.cast 0) at t
  rwa [A.shift,A.neg_neg,A.zero_left,B.shift,B.neg_neg,B.zero_left] at t

theorem equal (h : Parallel b ps) (room : 6 ≤ b)
    {x y : A.V} {u v : B.V} (a : Seen ps x u) (c : Seen ps y v) :
    x = y ↔ u = v := by
  have f := h.compare room a c
  have g := h.compare room c a
  exact ⟨fun e => B.antisymm (f.mp (by rw [e]; apply A.refl)) (g.mp (by rw [e]; apply A.refl)),
    fun e => A.antisymm (f.mpr (by rw [e]; apply B.refl)) (g.mpr (by rw [e]; apply B.refl))⟩

def need (b : Nat) : Nat → Nat
  | 0 => b
  | k+1 => need (Linear.grow b) k

theorem need_step (b k : Nat) : need b (k+1) = Linear.grow (need b k) := by
  induction k generalizing b with
  | zero => rfl
  | succ k ih => exact ih (Linear.grow b)

theorem need_mono {m n : Nat} (b : Nat) (le : m ≤ n) : need b m ≤ need b n := by
  induction le with
  | refl => exact Nat.le_refl _
  | step h ih => rw [need_step]; exact Nat.le_trans ih (Linear.le_grow _)

/-- The number of new labels determines how many projections to budget.
    The old environment may already carry arbitrarily many labels. -/
theorem add_many (xs : List A.V) (h : Parallel (need b xs.length) ps) :
    ∃ qs : Pairs A B, Parallel b qs ∧ (∀ p ∈ ps, p ∈ qs) ∧ ∀ x ∈ xs, ∃ y, (x,y) ∈ qs := by
  induction xs generalizing ps with
  | nil => exact ⟨ps,h,fun _ m => m,by simp⟩
  | cons x xs ih =>
    rw [List.length_cons,need_step] at h
    obtain ⟨y,h⟩ := h.extend x
    obtain ⟨qs,m,incl,labels⟩ := ih h
    refine ⟨qs,m,fun p z => incl p (.tail _ z),?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl|mem
    · exact ⟨y,incl _ (.head _)⟩
    · exact labels _ mem

end Parallel
end InvarGenT.Rational
