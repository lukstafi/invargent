import JCA.Designated.Marks

namespace JCA.Designated.Marks
open Pattern Decision

variable {S X : Type} {rank : S → Nat}

theorem all_nodes (p : Pattern rank X) {t} (h : t ∈ written p) :
    ∃ g args, t = node g args := by
  induction p with
  | hole => contradiction
  | node g args ih =>
    rcases List.mem_cons.mp h with rfl | m
    · exact ⟨_,_,rfl⟩
    obtain ⟨_,mem,hit⟩ := List.mem_flatten.mp m
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp mem
    exact ih i hit

theorem listed (E : Constraint rank X) (p) (h : p ∈ syntaxNodes E) : ∃ g args, p = node g args := by
  obtain ⟨_,_,mem⟩ := List.mem_flatMap.mp h
  exact (List.mem_append.mp mem).elim (all_nodes _) (all_nodes _)

variable [DecidableEq X] [DecidableEq S] (base : Tree rank) (G : X → Pattern rank X)

attribute [local instance] termEq

theorem alphabet (ts : List (Pattern rank X)) (concrete : ∀ t ∈ ts, ∃ f args, t = node f args)
    (V : X → Pattern rank X) (p : Pattern rank X) :
    UsesOnly (letters base ts) (rebuild base (ts.map (sub V)) G p) := by
  induction p with
  | hole => trivial
  | node g args ih =>
    rw [rebuild]
    split
    · rename_i h
      obtain ⟨t,m,e⟩ := List.mem_map.mp h
      obtain ⟨f,ps,rfl⟩ := concrete t m
      cases (Pattern.node.inj e).1
      exact ⟨List.mem_append_right _ (List.mem_filterMap.mpr ⟨_,m,rfl⟩),ih⟩
    · exact uses_lift ..

theorem depth (M : List (Pattern rank X)) (p : Pattern rank X) :
    height (rebuild base M G p) ≤ M.length + height (lift (X := X) base) := by
  suffices ∀ xs : List (Pattern rank X),
      (∀ t ∈ M, height t ≤ height (p.sub G) → t ∈ xs) →
      height (rebuild base M G p) ≤ xs.length + height (lift (X := X) base)
      from this M (fun _ h _ => h)
  have one : 1 ≤ height (lift (X := X) base) := by
    cases base; rw [lift,height]; omega
  induction p with
  | hole x =>
    intro xs _
    rw [rebuild,height]
    omega
  | node g args ih =>
    intro xs cover
    rw [rebuild]
    split
    · rename_i mem
      let here := (node g args).sub G
      have hit : here ∈ xs := cover here mem (Nat.le_refl _)
      have len := List.length_erase_of_mem hit
      have lenPos := List.length_pos_of_mem hit
      rw [height,show xs.length + height (lift (X := X) base) =
        (xs.erase here).length + height (lift (X := X) base) + 1 by omega]
      apply Nat.succ_le_succ
      apply max_le
      intro d md
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp md
      have lt : height ((args i).sub G) < height here := by
        unfold here
        rw [sub,height]
        exact Nat.lt_succ_of_le (le_max (List.mem_ofFn.mpr ⟨i,rfl⟩))
      exact ih i (xs.erase here) (by
        intro t m h
        have less := Nat.lt_of_le_of_lt h lt
        have ne : t ≠ here := fun e => Nat.lt_irrefl _ (e ▸ less)
        exact (List.mem_erase_of_ne ne).mpr (cover _ m (Nat.le_of_lt less)))
    · omega

end JCA.Designated.Marks
