import InvarGenT.Multi.Graph

namespace InvarGenT.Lattice.Multi.Cover
variable {α : Type} [DecidableEq α] {g : Graph α} {n : Nat} {pins : List α}

/-- Remove all edges hit by one chosen vertex. -/
def drop (x : α) (g : Graph α) : Graph α :=
  g.filter fun e => decide (e.1 ≠ x ∧ e.2 ≠ x)

theorem hit_drop {x : α} (h : Hits pins (drop x g)) : Hits (x::pins) g := by
  intro e m
  by_cases left : e.1 = x
  · exact .inl (List.mem_cons.mpr (.inl left))
  by_cases right : e.2 = x
  · exact .inr (List.mem_cons.mpr (.inl right))
  specialize h e (List.mem_filter.mpr ⟨m,decide_eq_true ⟨left,right⟩⟩)
  exact h.imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)

theorem erase {x : α} (h : Hits pins g) : Hits (pins.erase x) (drop x g) := by
  intro e m
  obtain ⟨mem,fresh⟩ := List.mem_filter.mp m
  obtain ⟨left,right⟩ := of_decide_eq_true fresh
  exact (h e mem).imp (List.mem_erase_of_ne left).mpr (List.mem_erase_of_ne right).mpr

/-- Every cover must take an endpoint of the first uncovered edge. -/
def find : Nat → Graph α → Option (List α)
  | _, [] => some []
  | 0, _::_ => none
  | d+1, (x,y)::es =>
    match find d (drop x es) with
    | some xs => some (x::xs)
    | none => List.cons y <$> find d (drop y es)

theorem sound (ok : find n g = some pins) : Hits pins g ∧ pins.length ≤ n := by
  induction n generalizing g pins with
  | zero =>
    cases g with
    | nil => cases ok; exact ⟨by simp [Hits],Nat.le_refl _⟩
    | cons => contradiction
  | succ d ih =>
    cases g with
    | nil => cases ok; exact ⟨by simp [Hits],Nat.zero_le _⟩
    | cons e es =>
      obtain ⟨x,y⟩ := e
      rw [find] at ok
      split at ok
      · rename_i xs win
        cases ok
        obtain ⟨h,k⟩ := ih win
        refine ⟨?_, Nat.succ_le_succ k⟩
        intro e mem
        rcases List.mem_cons.mp mem with rfl | tail
        · exact .inl (.head _)
        · exact hit_drop h _ tail
      · obtain ⟨ys,win,rfl⟩ := Option.map_eq_some.mp ok
        obtain ⟨h,k⟩ := ih win
        refine ⟨?_, Nat.succ_le_succ k⟩
        intro e mem
        rcases List.mem_cons.mp mem with rfl | tail
        · exact .inr (.head _)
        · exact hit_drop h _ tail

theorem complete (cover : Hits pins g) (small : pins.length ≤ n) : (find n g).isSome := by
  induction n generalizing g pins with
  | zero =>
    cases g with
    | nil => rfl
    | cons e es =>
      have hit := cover e (.head _)
      have nil : pins = [] := List.eq_nil_of_length_eq_zero (by omega)
      simp [nil] at hit
  | succ d ih =>
    cases g with
    | nil => rfl
    | cons e es =>
      obtain ⟨x,y⟩ := e
      have tail : Hits pins es := fun e m => cover _ (List.mem_cons_of_mem _ m)
      have smaller (v : α) (m : v ∈ pins) : (pins.erase v).length ≤ d := by
        rw [List.length_erase_of_mem m]
        omega
      rw [find]
      split
      · rfl
      · rename_i none
        rcases cover _ (.head _) with hx | hy
        · have win := ih (erase tail) (smaller x hx)
          rw [none] at win
          contradiction
        · rw [Option.isSome_map]
          exact ih (erase tail) (smaller y hy)

def minimum : Nat → Graph α → Option (List α)
  | 0, g => find 0 g
  | n+1, g =>
    match minimum n g with
    | some xs => some xs
    | none => find (n+1) g

theorem minimum_complete (h : Hits pins g) (small : pins.length ≤ n) :
    (minimum n g).isSome := by
  cases n with
  | zero => exact complete h small
  | succ n => rw [minimum]; split; exact rfl; exact complete h small

theorem minimum_sound (ok : minimum n g = some pins) :
    Hits pins g ∧ pins.length ≤ n ∧ ∀ ys, Hits ys g → pins.length ≤ ys.length := by
  induction n with
  | zero =>
    obtain ⟨h,k⟩ := sound (show find 0 g = some pins from ok)
    exact ⟨h,k,fun _ _ => Nat.le_trans k (Nat.zero_le _)⟩
  | succ d ih =>
    rw [minimum] at ok
    split at ok
    · rename_i xs win
      cases ok
      obtain ⟨h,k,best⟩ := ih win
      exact ⟨h,Nat.le_succ_of_le k,best⟩
    · rename_i none
      obtain ⟨h,k⟩ := sound ok
      refine ⟨h,k,fun ys hit => ?_⟩
      by_cases tiny : ys.length ≤ d
      · have success := minimum_complete hit tiny
        rw [none] at success
        contradiction
      · omega

/-- Upper bound counting even the branches skipped on early success. -/
def trials : Nat → Graph α → Nat
  | _, [] => 1
  | 0, _::_ => 1
  | d+1, (x,y)::es => 1 + trials d (drop x es) + trials d (drop y es)

theorem trials_bound (n : Nat) (g : Graph α) : trials n g + 1 ≤ 2^(n+1) := by
  induction n generalizing g with
  | zero => cases g <;> exact Nat.le_refl _
  | succ d ih =>
    rw [Nat.pow_succ]
    cases g with
    | nil => rw [trials]; have := Nat.pow_pos (a := 2) (n := d+1) (by decide); omega
    | cons e es =>
      obtain ⟨x,y⟩ := e
      rw [trials]
      have left := ih (drop x es)
      have right := ih (drop y es)
      omega

end InvarGenT.Lattice.Multi.Cover
