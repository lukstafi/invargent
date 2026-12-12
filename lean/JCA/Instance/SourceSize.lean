import JCA.Instance.Reduction
import JCA.Instance.MacroSize

namespace JCA.Binary.Problem.Index
open Graph

variable {G I H : Type} {L : Layout (G ⊕ I)} {R : Problem L H}

def Downward (ts : List (Source L H)) :=
  ∀ (g : G) (xs : Fin (rank L g) → Source L H), .node g xs ∈ ts → ∀ i, xs i ∈ ts

/-- A bound on the input, counting each source subtree once per list.
    The width bound counts the cost of writing a tuple of children. The
    bound on tags includes all numbered hypotheses, even unused ones. -/
structure Input (E : R.Index) (n : Nat) where
  terms : List (Source L H)
  ground : List (Ground L)
  lhs : ∀ i, R.lhs i ∈ terms
  rhs : ∀ i, R.rhs i ∈ terms
  left : ∀ i k, R.member i k → R.left k ∈ ground
  right : ∀ i k, R.member i k → R.right k ∈ ground
  closed : Downward terms
  closedGround : Downward ground
  size : terms.length + ground.length ≤ n
  width : ∀ g, rank L g ≤ n
  tags : L.bound ≤ n
  data : E.data.items.length ≤ n
  goals : E.goals.items.length ≤ n

namespace Input
variable {E : R.Index} {n : Nat} (B : E.Input n)

/-- Reserve one root for the full encoding of each source node. -/
def shared : List (Bin R.Var) :=
  B.terms.map (encode L R.symbolic.inputs) ++ B.ground.map (fun t => constTree (code L t))

theorem shared_length : B.shared.length ≤ n := by
  simpa [shared] using B.size

theorem term_ref {t : Source L H} (h : t ∈ B.terms) :
    (extra B.shared (encode L R.symbolic.inputs t)).length = 0 :=
  free _ (List.mem_append_left _ (List.mem_map.mpr ⟨t,h,rfl⟩))

theorem ground_ref {t : Ground L} (h : t ∈ B.ground) :
    (extra B.shared (constTree (code L t))).length = 0 :=
  free _ (List.mem_append_right _ (List.mem_map.mpr ⟨t,h,rfl⟩))

theorem encoded_cost {t : Source L H} (h : t ∈ B.terms) :
    cost B.shared (encode L R.symbolic.inputs t) ≤ nodeBound n := by
  cases t with
  | hole x =>
    change cost B.shared (.hole (.inl (.inl x))) ≤ _
    rw [hole_cost]
    unfold nodeBound
    omega
  | node g xs =>
    rw [encode]
    apply suffix_cost _ _ B.tags (Nat.zero_le _)
    · rw [List.length_ofFn]
      have := B.width g
      omega
    · intro t mem
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp mem
      rw [B.term_ref (B.closed _ _ h j)]
      decide

theorem cut_cost {t : Ground L} (h : t ∈ B.ground) {j : Nat} (start : j ≤ L.m) :
    cost B.shared (constTree (cut L j t)) ≤ nodeBound n := by
  cases t with
  | hole x => exact x.elim
  | node g xs =>
    rw [cut, constTree, suffix_sub, map_ofFn]
    apply suffix_cost _ _ B.tags start
    · rw [List.length_ofFn]
      have := B.width g
      omega
    · intro t mem
      obtain ⟨k,rfl⟩ := List.mem_ofFn.mp mem
      exact Nat.le_trans (Nat.le_of_eq (B.ground_ref (B.closedGround _ _ h k))) (Nat.zero_le _)

theorem shared_cost (t : Bin R.Var) (mem : t ∈ B.shared) : cost B.shared t ≤ nodeBound n := by
  rcases List.mem_append.mp mem with openMem | groundMem
  · obtain ⟨_,h,rfl⟩ := List.mem_map.mp openMem
    exact B.encoded_cost h
  · obtain ⟨_,h,rfl⟩ := List.mem_map.mp groundMem
    simpa using B.cut_cost h (Nat.zero_le _)

theorem cell_cost {t : Source L H} (mem : t ∈ B.terms) (i : I) {j : Nat} (start : j ≤ L.m)
    {tail : Bin R.Var} (ok : cost B.shared tail ≤ 1) :
    cost B.shared (suffix L j (.inr i) [encode L R.symbolic.inputs t,tail]) ≤ nodeBound n := by
  apply suffix_cost _ _ B.tags start
  · simp
  · intro x h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · rw [B.term_ref mem]; decide
    · exact Nat.le_trans (extra_le _ _) ok

theorem tail_cost {i : I} (u : R.Use i) :
    cost B.shared (u.openTail R.symbolic.inputs) ≤ nodeBound n := by
  cases u with
  | last => exact B.cell_cost (B.rhs _) i L.positive (Nat.le_refl _)
  | hyp k h side =>
    have start := (R.range _ _ h).2
    cases side
    · exact B.cut_cost (B.left _ _ h) start
    · exact B.cut_cost (B.right _ _ h) start

end Input
end JCA.Binary.Problem.Index
