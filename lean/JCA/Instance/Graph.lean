import JCA.Instance.Equations

/- A term graph is a finite list closed under taking children. Indexing
   equal trees once gives at most the length of this list. Each edge
   decreases the number of nodes, so sharing cannot create a cycle. -/
namespace JCA.Binary.Graph

variable {V A : Type}

/-- The children of every fork are in this fragment or in the table
    of shared roots. -/
def Supported (base nodes : List (Bin V)) :=
  ∀ l r, .fork l r ∈ nodes →
    (l ∈ base ∨ l ∈ nodes) ∧ (r ∈ base ∨ r ∈ nodes)

def Contains (nodes roots : List (Bin V)) :=
  Supported [] nodes ∧ ∀ t ∈ roots, t ∈ nodes

variable (base : List (Bin V))

open Classical in
noncomputable def expand : Bin V → List (Bin V)
  | .fork l r => .fork l r ::
      (if l ∈ base then [] else expand l) ++ (if r ∈ base then [] else expand r)
  | t => [t]

open Classical in
noncomputable def extra (t : Bin V) : List (Bin V) :=
  if t ∈ base then [] else expand base t

theorem expand_fork (l r : Bin V) :
    expand base (.fork l r) = .fork l r :: (extra base l ++ extra base r) := by
  rw [expand, List.cons_append]; rfl

theorem root (t : Bin V) : t ∈ expand base t := by
  cases t <;> simp [expand]

private theorem extra_root (t : Bin V) : t ∈ base ∨ t ∈ extra base t := by
  unfold extra
  split
  · exact .inl (by assumption)
  · exact .inr (root _ _)

private theorem supported_append {a b : List (Bin V)}
    (ha : Supported base a) (hb : Supported base b) : Supported base (a ++ b) := by
  intro l r h
  simp only [List.mem_append] at *
  rcases h with left | right
  · obtain ⟨p,q⟩ := ha l r left
    exact ⟨p.imp_right Or.inl,q.imp_right Or.inl⟩
  · obtain ⟨p,q⟩ := hb l r right
    exact ⟨p.imp_right Or.inr,q.imp_right Or.inr⟩

private theorem supported_extra {t : Bin V} (h : Supported base (expand base t)) :
    Supported base (extra base t) := by
  unfold extra
  split
  · exact fun _ _ h => nomatch h
  · exact h

theorem supported_expand (t : Bin V) : Supported base (expand base t) := by
  induction t with
  | a | b | hole => simp [Supported,expand]
  | fork lhs rhs ih jh =>
    rw [expand_fork]
    intro l r mem
    simp only [List.mem_cons] at *
    rcases mem with eq | tail
    · cases eq
      exact ⟨(extra_root _ _).imp_right (fun h => .inr (List.mem_append_left _ h)),
        (extra_root _ _).imp_right (fun h => .inr (List.mem_append_right _ h))⟩
    · have ht := supported_append base (supported_extra base ih) (supported_extra base jh)
      exact ⟨(ht l r tail).1.imp_right Or.inr,(ht l r tail).2.imp_right Or.inr⟩

theorem supported_all (roots : List (Bin V)) :
    Supported base (roots.flatMap (expand base)) := by
  induction roots with
  | nil => simp [Supported]
  | cons t ts ih =>
    rw [List.flatMap_cons]
    exact supported_append base (supported_expand _ _) ih

/-- Pay for each shared root exactly once per entry, expanding both
    its children up to the next references to shared roots. -/
theorem contains_all (roots : List (Bin V)) :
    Contains ((base ++ roots).flatMap (expand base)) roots := by
  let nodes := (base ++ roots).flatMap (expand base)
  have incl (t : Bin V) (h : t ∈ base ++ roots) : t ∈ nodes :=
    List.mem_flatMap.mpr ⟨t,h,root _ _⟩
  have child {t : Bin V} (h : t ∈ base ∨ t ∈ nodes) : t ∈ [] ∨ t ∈ nodes :=
    .inr (h.elim (fun hb => incl _ (List.mem_append_left _ hb)) id)
  refine ⟨?_,fun t h => incl t (List.mem_append_right _ h)⟩
  intro l r h
  have pair := supported_all base (base ++ roots) l r h
  exact ⟨child pair.1,child pair.2⟩

noncomputable def cost (t : Bin V) := (expand base t).length

theorem cost_fork (l r : Bin V) :
    cost base (.fork l r) = (extra base l).length + (extra base r).length + 1 := by
  simp [cost,expand_fork]

theorem extra_le (t : Bin V) : (extra base t).length ≤ cost base t := by
  unfold extra
  split
  · exact Nat.zero_le _
  · exact Nat.le_refl _

theorem free {t : Bin V} (h : t ∈ base) : (extra base t).length = 0 := by
  simp [extra,h]

theorem fork_le (l r : Bin V) :
    cost base (.fork l r) ≤ cost base l + cost base r + 1 := by
  rw [cost_fork]
  exact Nat.succ_le_succ (Nat.add_le_add (extra_le _ _) (extra_le _ _))

theorem length_flatMap {B : Type} (xs : List A) (f : A → List B) (d : Nat)
    (bound : ∀ x ∈ xs, (f x).length ≤ d) :
    (xs.flatMap f).length ≤ xs.length * d := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    have this := ih fun y hy => bound _ (.tail x hy)
    have first := bound x (.head _)
    omega

theorem graph_bound (roots : List (Bin V)) {k b : Nat}
    (localBound : ∀ t ∈ base, cost base t ≤ k)
    (rootBound : ∀ t ∈ roots, cost base t ≤ b) :
    ∃ nodes, Contains nodes roots ∧ nodes.length ≤ base.length * k + roots.length * b := by
  refine ⟨_,contains_all base roots,?_⟩
  rw [List.flatMap_append, List.length_append]
  exact Nat.add_le_add (length_flatMap _ _ _ localBound) (length_flatMap _ _ _ rootBound)

end JCA.Binary.Graph
