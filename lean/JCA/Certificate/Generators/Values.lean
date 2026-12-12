import JCA.Certificate.Generators.Spec

namespace JCA.Certificate.Generators
open Pattern Classical
variable {S : Type} {rank : S → Nat} {n : Nat}

theorem no_child (z : Zero rank) {g : S} {args : Fin (rank g) → Term rank n}
    (h : node g args = z.term) (i : Fin (rank g)) : False := by
  have eq : g = z.letter := (Pattern.node.inj h).1
  have no : rank g = 0 := (congrArg rank eq).trans z.nullary
  have pos := i.isLt
  omega

@[simp] theorem sub_zero (z : Zero rank) (ν : Bodies rank n) : z.term.sub ν = z.term := by
  rw [Zero.term,sub]; congr 1; funext i
  exact (no_child (n := n) z rfl i).elim

variable (z : Zero rank) (marks : List (Term rank n))

/-- At a constructor, the whole value decides whether its children
    survive. Residual variables stand for distinct rigid letters. -/
noncomputable def shrink : Term rank n → Term rank n
  | .hole x => .hole x
  | .node g args =>
    if node g args ∈ marks then node g (fun j => shrink (args j)) else z.term

theorem shrink_mark {g : S} {args : Fin (rank g) → Term rank n}
    (h : node g args ∈ marks) :
    shrink z marks (node g args) = node g (fun j => shrink z marks (args j)) := by
  rw [shrink,if_pos h]

@[simp] theorem shrink_zero : shrink z marks z.term = z.term := by
  rw [Zero.term,shrink]
  split
  · congr 1; funext i
    exact (no_child (n := n) z rfl i).elim
  · rfl

def holes (rank : S → Nat) (n : Nat) : List (Term rank n) := List.ofFn hole

@[simp] theorem holes_length : (holes rank n).length = n := by simp [holes]

@[simp] theorem hole_mem (x : Fin n) : hole x ∈ holes rank n :=
  List.mem_ofFn.mpr ⟨x,rfl⟩

/-- Values at *all* raw subterms fit in this one table, including
    subterms outside the original strategy. -/
noncomputable def pool : List (Term rank n) :=
  marks.map (shrink z marks) ++ holes rank n ++ [z.term]

@[simp] theorem pool_length : (pool z marks).length = marks.length + n + 1 := by
  simp [pool,Nat.add_assoc]

theorem in_pool (t : Term rank n) : shrink z marks t ∈ pool z marks := by
  simp only [pool,List.mem_append,List.mem_singleton]
  cases t with
  | hole x => exact .inl (.inr (hole_mem x))
  | node g args =>
    by_cases h : node g args ∈ marks
    · exact .inl (.inl (List.mem_map.mpr ⟨_,h,rfl⟩))
    · exact .inr (by rw [shrink,if_neg h])

theorem from_pool {t : Term rank n} (h : t ∈ pool z marks) : ∃ s, shrink z marks s = t := by
  simp only [pool,List.mem_append,List.mem_singleton,holes,List.mem_ofFn,List.mem_map] at h
  rcases h with ((⟨s,_,rfl⟩|⟨x,rfl⟩)|rfl)
  · exact ⟨_,rfl⟩
  · exact ⟨hole x,rfl⟩
  · exact ⟨_,shrink_zero z marks⟩

theorem closed_pool : Closed (pool z marks) := by
  intro g args mem i
  obtain ⟨s,h⟩ := from_pool z marks mem
  cases s with
  | hole => contradiction
  | node f children =>
    rw [shrink] at h
    split at h
    · cases h; exact in_pool z marks _
    · exact (no_child z h.symm i).elim

end JCA.Certificate.Generators
