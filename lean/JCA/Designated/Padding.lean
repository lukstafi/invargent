import JCA.Designated.Visible

namespace JCA.Designated.Seed
open Pattern Certificate

variable {S X B : Type} {rank : S → Nat} {n : Nat}
    {p q u : Pattern rank X} {x : X} {ds : List Nat}

/-- Trace one failure, stopping at a genuine binding. Existence of a
    satisfying assignment rules out constructor clashes. -/
theorem detect {t η : X → Tree rank} (active : p.eval η = q.eval η)
    (miss : p.eval t ≠ q.eval t) : ∃ ds x u, Walk p q ds x u ∧ t x ≠ u.eval t := by
  induction p generalizing q with
  | hole x =>
    exact ⟨_,_,_,.left x q (fun h => miss (congrArg _ h)),miss⟩
  | node g args ih =>
    cases q with
    | hole x => exact ⟨_,_,_,.right x _ (fun h => miss (congrArg _ h.symm)),Ne.symm miss⟩
    | node f ys =>
      cases (Tree.node.inj active).1
      have child : ∃ i, (args i).eval t ≠ (ys i).eval t := by
        apply Classical.byContradiction
        intro no
        apply miss
        rw [eval,eval]
        exact congrArg _ (funext fun i => Classical.byContradiction fun h => no ⟨i,h⟩)
      obtain ⟨i,h⟩ := child
      obtain ⟨_,_,_,w,a⟩ := ih i (congrFun (eq_of_heq (Tree.node.inj active).2) i) h
      exact ⟨_,_,_,.down i w,a⟩

theorem monadic (unary : ∀ g, rank g ≤ 1) (w : Walk p q ds x u) (y : X)
    (occ : occurs y p ∨ occurs y q) : y = x ∨ occurs y u := by
  induction w with
  | left => exact occ
  | right => exact occ.symm
  | @down g xs ys i _ _ _ _ ih =>
    have uniq (j : Fin (rank g)) : j = i := by
      have := unary g
      exact Fin.ext (by omega)
    apply ih
    rcases occ with ⟨j,h⟩ | ⟨j,h⟩
    · cases uniq j; exact .inl h
    · cases uniq j; exact .inr h

variable (b : Branch rank)

def pad : List (Fin n) → Pattern rank (Var n B) → Pattern rank (Var n B)
  | [], p => p
  | i::is, p => node b.letter (fun j => if j.val = 0 then pad is p else hole (.inl i))

def padEq (is : List (Fin n)) (e : Eqn rank (Var n B)) :=
  Eqn.mk (pad b is e.lhs) (pad b is e.rhs)

theorem pad_iff (is : List (Fin n)) (e : Eqn rank (Var n B)) (t : Var n B → Tree rank) :
    (padEq b is e).lhs.eval t = (padEq b is e).rhs.eval t ↔ e.lhs.eval t = e.rhs.eval t := by
  unfold padEq; dsimp
  induction is with
  | nil => exact Iff.rfl
  | cons i is ih =>
    rw [pad,pad,eval,eval,← ih]
    constructor
    · intro h
      have := b.enough
      exact congrFun (eq_of_heq (Tree.node.inj h).2) ⟨0,by omega⟩
    · intro h
      congr 1
      funext j
      split
      · exact h
      · rfl

theorem pad_occ (is : List (Fin n)) (p : Pattern rank (Var n B)) (x) :
    occurs (.inl x) (pad b is p) ↔ x ∈ is ∨ occurs (.inl x) p := by
  induction is with
  | nil => simp [pad]
  | cons i is ih =>
    rw [pad,occurs,List.mem_cons,or_assoc,← ih]
    have := b.enough
    constructor
    · rintro ⟨j,h⟩
      split at h
      · exact .inr h
      · exact .inl (Sum.inl.inj h)
    · rintro (rfl | occ)
      · exact ⟨⟨1,by omega⟩,rfl⟩
      · exact ⟨⟨0,by omega⟩,occ⟩

theorem pad_uses (is : List (Fin n)) (e : Eqn rank (Var n B)) (x) :
    Uses (padEq b is e) x ↔ x ∈ is ∨ Uses e x := by
  simp only [uses_iff,padEq,pad_occ]
  exact ⟨fun h => h.elim (Or.imp id .inl) (Or.imp id .inr),
    fun h => h.elim (fun a => .inl (.inl a)) (Or.imp .inr .inr)⟩

end JCA.Designated.Seed
