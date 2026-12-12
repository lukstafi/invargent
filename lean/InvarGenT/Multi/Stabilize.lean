import InvarGenT.Multi.Direct

namespace InvarGenT.Lattice.Multi

namespace Bits
variable {α : Type} {a b : Bits α}
theorem pending_mono (h : a.Below b) (xs : List α) : b.pending xs ≤ a.pending xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    simp only [pending,List.countP_cons]
    apply Nat.add_le_add ih
    by_cases yes : a x
    · simp [yes,h _ yes]
    · cases a' : b x <;> simp [Bool.eq_false_iff.mpr yes,a']

theorem pending_lt [DecidableEq α] (le : a.Below b) {xs : List α} {x : α} (m : x ∈ xs)
    (off : ¬ a x) (on : b x) : b.pending xs < a.pending xs :=
  Nat.lt_of_le_of_lt (pending_mono (after le on) _) (decrease m (Bool.eq_false_iff.mpr off))

/-- A synchronous iteration whose observed bits only turn on. As long
    as the process changes, every preceding round also changed a bit. -/
theorem stabilizes [DecidableEq α] (xs : List α) (s : Nat → Bits α)
    (grow : ∀ n, (s n).Below (s (n+1)))
    (only : ∀ n x, s (n+1) x → ¬ s n x → x ∈ xs)
    (steady : ∀ n, s (n+1) = s n → s (n+2) = s (n+1)) :
    s (xs.length+1) = s xs.length := by
  have drop (n : Nat) (neq : s (n+1) ≠ s n) : (s (n+1)).pending xs < (s n).pending xs := by
    obtain ⟨x,m⟩ := Classical.not_forall.mp (fun eq => neq (funext eq))
    have on : s (n+1) x := by
      by_cases yes : s (n+1) x
      · exact yes
      · exact (m (Bool.eq_iff_iff.mpr ⟨fun h => (yes h).elim,grow n x⟩)).elim
    have off : ¬s n x := fun h => m (on.trans h.symm)
    exact pending_lt (grow n) (only n x on off) off on
  have count (n : Nat) (neq : s (n+1) ≠ s n) :
      n+1 + (s (n+1)).pending xs ≤ (s 0).pending xs := by
    have lt := drop n neq
    induction n with
    | zero => omega
    | succ n ih =>
      have prev := mt (steady n) neq
      have bound := ih prev (drop _ prev)
      omega
  apply Classical.byContradiction
  intro no
  have bound := Nat.le_trans (count xs.length no) List.countP_le_length
  omega

end Bits

namespace Task
variable {p : Order} (D : Task p)

def pattern (d : Direction) (v : Point p) (t : Terms p) : Bits Name :=
  fun x => v.val (t x) == d.bit

theorem advance_pattern (d : Direction) (v : Point p) (t : Terms p) (x : Name) :
    pattern d v (D.advance d t) x ↔
      x ∈ D.hidden ∧ ∃ e ∈ D.goals,
        d.head e = .name x ∧ (D.fill v t).val (d.body e) = d.bit := by
  simp only [pattern,beq_iff_eq,advance_iff]

theorem deterministic {d : Direction} {v : Point p} {t u : Terms p}
    (eq : pattern d v t = pattern d v u) :
    pattern d v (D.advance d t) = pattern d v (D.advance d u) := by
  have same : D.fill v t = D.fill v u := by
    unfold fill
    congr 1
    funext x
    have h := congrFun eq x
    have recover : ∀ b x y : Bool, (x == b) = (y == b) → x = y := by decide
    exact recover d.bit _ _ h
  funext x
  rw [Bool.eq_iff_iff,D.advance_pattern,D.advance_pattern,same]

variable {v : Point p} {d : Direction} {t u : Terms p}

theorem fill_mono (le : (pattern d v t).Below (pattern d v u)) (s : Tree p) :
    (D.fill v t).val s = d.bit → (D.fill v u).val s = d.bit := by
  have bit (x : Name) : v.val (t x) = d.bit → v.val (u x) = d.bit := by
    simpa only [pattern,beq_iff_eq] using le x
  cases d with
  | low =>
    have up : Point.Above s.reads (D.fill v t) (D.fill v u) := by
      refine ⟨fun _ h => h, fun x _ => ?_⟩
      by_cases m : x ∈ D.hidden
      · simpa only [fill,write,if_pos m] using bit x
      · simp [fill,write,m]
    exact Point.up up (fun _ h => h)
  | high =>
    have up : Point.Above s.reads (D.fill v u) (D.fill v t) := by
      refine ⟨fun _ h => h,fun x _ => ?_⟩
      by_cases m : x ∈ D.hidden
      · simp only [fill,write,if_pos m]
        intro yes
        cases eq : v.val (t x) with
        | true => rfl
        | false => exact (Bool.eq_false_iff.mp (bit x eq) yes).elim
      · simp [fill,write,m]
    exact fun no => Bool.eq_false_iff.mpr fun yes =>
      Bool.eq_false_iff.mp no (Point.up up (fun _ m => m) yes)

theorem growing (d : Direction) (v : Point p) (i : Nat) :
    (pattern d v (D.rounds d i)).Below (pattern d v (D.rounds d (i+1))) := by
  induction i with
  | zero =>
    intro x hit
    cases d <;> simp [pattern,rounds,extreme,Direction.bit,Point.val,Tree.eval,
      Point.atBit,boolDL] at hit
  | succ i ih =>
    intro x hit
    obtain ⟨hx,e,m,eq,on⟩ := (D.advance_pattern ..).mp hit
    exact (D.advance_pattern ..).mpr ⟨hx,e,m,eq,D.fill_mono ih _ on⟩

/-- The number of rounds depends on the number of hidden names alone.
    This calculation does not enumerate the input rows. -/
theorem stable (d : Direction) (v : Point p) :
    pattern d v (D.advance d (D.direct d)) = pattern d v (D.direct d) := by
  apply Bits.stabilizes D.hidden (fun i => pattern d v (D.rounds d i))
  · exact D.growing d v
  · intro i x yes _
    exact ((D.advance_pattern ..).mp yes).1
  · intro i eq
    exact D.deterministic eq

theorem direct_bound (d : Direction) (v : Point p) {e : Edge p} (m : e ∈ D.goals)
    {x : Name} (hx : x ∈ D.hidden) (eq : d.head e = .name x)
    (bit : (D.fill v (D.direct d)).val (d.body e) = d.bit) :
    (D.fill v (D.direct d)).val (d.head e) = d.bit := by
  have yes := (D.advance_pattern d v (D.direct d) x).mpr ⟨hx,e,m,eq,bit⟩
  rw [D.stable] at yes
  rw [eq]
  simpa only [fill,write,Point.val,Tree.eval,if_pos hx,pattern,beq_iff_eq] using yes

end Task
end InvarGenT.Lattice.Multi
