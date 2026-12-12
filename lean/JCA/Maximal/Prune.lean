import JCA.Maximal.Bound

namespace JCA.Maximal
open Pattern Certificate
variable {S X Y : Type} {rank : S → Nat} {n : Nat}

abbrev Candidate (rank : S → Nat) (n : Nat) := Tuple rank n Nat

/-- At any occurrence, replace the subtree by a name. Keeping a
    constructor permits independent cuts in its children. -/
def cuts (k : Nat) : Pattern rank X → List (Pattern rank Nat)
  | .hole _ => (List.range k).map hole
  | .node g args => (List.range k).map hole ++
    (Decision.tuples (rank g) fun i => cuts k (args i)).map (node g)

def prunings (Q : Tuple rank n Y) : List (Candidate rank n) :=
  Decision.tuples n (fun i => cuts (width Q) (Q i))

theorem cut_sub (σ : X → Pattern rank Y) (tag : X → Nat) (k : Nat)
    (p : Pattern rank X) (bounded : ∀ x, occurs x p → tag x < k) :
    p.sub (fun x => hole (tag x)) ∈ cuts k (p.sub σ) := by
  induction p with
  | hole x =>
    have mem : hole (rank := rank) (tag x) ∈ (List.range k).map hole :=
      List.mem_map.mpr ⟨_,List.mem_range.mpr (bounded x rfl),rfl⟩
    rw [sub,sub]
    cases σ x with
    | hole => exact mem
    | node => exact List.mem_append_left _ mem
  | node g args ih =>
    rw [sub,sub,cuts]
    exact List.mem_append_right _ (List.mem_map.mpr ⟨_,(Decision.mem_tuples ..).mpr
      (fun i => ih i (fun x h => bounded x ⟨i,h⟩)),rfl⟩)

theorem letters {k : Nat} {t : Pattern rank X} {p : Pattern rank Nat}
    (mem : p ∈ cuts k t) : ∀ x, occurs x p → x < k := by
  have leaf (q : Pattern rank Nat) (m : q ∈ (List.range k).map hole) :
      ∀ x, occurs x q → x < k := by
    obtain ⟨i,h,rfl⟩ := List.mem_map.mp m
    intro x occ
    cases (show x = i from occ)
    exact List.mem_range.mp h
  induction t generalizing p with
  | hole => exact leaf _ mem
  | node g args ih =>
    rw [cuts] at mem
    rcases List.mem_append.mp mem with left | right
    · exact leaf _ left
    obtain ⟨ys,m,rfl⟩ := List.mem_map.mp right
    rintro x ⟨i,h⟩
    exact ih i ((Decision.mem_tuples ..).mp m i) x h

theorem named (Q : Tuple rank n Y) {P : Candidate rank n} (mem : P ∈ prunings Q)
    (i : Fin n) (x : Nat) (occ : occurs x (P i)) : x < width Q :=
  letters ((Decision.mem_tuples ..).mp mem i) _ occ

theorem numbered (base : Tree rank) (P : Tuple rank n X) :
    ∃ tag : X → Nat, (∀ i x, occurs x (P i) →
      tag x < (Thesis.Tuples.holes (names n) P).length) ∧
      inst (fun i => (P i).sub (fun x => hole (tag x))) = inst P := by
  classical
  let xs := Thesis.Tuples.holes (names n) P
  let tag := fun x => if h : ∃ j : Fin xs.length, xs[j] = x then h.choose.val else 0
  have hit (i) (x) (occ : occurs x (P i)) : ∃ j : Fin xs.length, xs[j] = x := by
    have mem : x ∈ xs := List.mem_flatMap.mpr ⟨i,mem_names i,(mem_vars ..).mpr occ⟩
    obtain ⟨j,lt,h⟩ := List.mem_iff_getElem.mp mem
    exact ⟨⟨j,lt⟩,h⟩
  refine ⟨tag,?_,?_⟩
  · intro i x occ
    unfold tag
    rw [dif_pos (hit i x occ)]
    exact (hit i x occ).choose.isLt
  · funext g
    apply propext
    constructor
    · rintro ⟨ρ,eq⟩
      exact ⟨fun x => ρ (tag x),fun i => by simpa only [eval_sub,eval] using eq i⟩
    · rintro ⟨θ,eq⟩
      let ρ := fun j : Nat => if h : j < xs.length then θ xs[j] else base
      refine ⟨ρ,?_⟩
      intro i
      rw [eq i,eval_sub]
      apply congr_eval
      intro x occ
      have found := hit i x occ
      simp only [eval,tag,dif_pos found,ρ,dif_pos found.choose.isLt]
      exact congrArg θ found.choose_spec.symm

/-- The seed and the generalization may have arbitrary parameter types.
    No enumeration of the constructor alphabet is needed. -/
theorem prune_complete (A : Alphabet rank) (P : Tuple rank n X) (Q : Tuple rank n Y)
    (above : Above (inst P) (inst Q)) :
    ∃ R ∈ prunings Q, inst R = inst P := by
  obtain ⟨σ,eq⟩ := (match_iff A P Q).mp above
  obtain ⟨tag,lt,same⟩ := numbered A.base P
  have le := (bounds A P Q above).2.2
  refine ⟨_,(Decision.mem_tuples ..).mpr ?_,same⟩
  intro i
  rw [← eq i]
  exact cut_sub σ tag _ _ (fun x occ => Nat.lt_of_lt_of_le (lt i x occ) le)

end JCA.Maximal
