import JCA.Designated.Certificate

namespace JCA.Designated.DAG
open Pattern Certificate Generators

variable {S : Type} {rank : S → Nat} {n : Nat}
    {U T : Mask n} {pub : Comparison n} {E : System rank n}
    {G σ : Bodies rank n} (z : Zero rank) (ms : List (Term rank n))

theorem shrink_scope (p : Term rank n) (i) (o : occurs i (shrink z ms p)) :
    occurs i p := by
  induction p with
  | hole => exact o
  | node g args ih =>
    rw [shrink] at o
    split at o
    · obtain ⟨j,h⟩ := o
      exact ⟨j,ih j h⟩
    · exact (z.closed i o).elim

variable [DecidablePred T]

noncomputable def term (T : Mask n) [DecidablePred T] (G σ : Bodies rank n) (i : Fin n) :=
  if T i then fill z ms G (σ i) else hole i

theorem term_allowed (a : Allowed T pub σ) :
    Allowed T pub (term z ms T G σ) := by
  constructor
  · exact fun i hi => if_neg hi
  · intro i hi j o
    rw [term,if_pos hi] at o
    exact a.2 i hi j (fill_scope z ms G o)

theorem term_eval (a : Allowed T pub σ) (i) :
    (term z ms T G σ i).sub (inputs z ms G) = shrink z ms ((σ i).sub G) := by
  rw [term]
  split
  · exact fill_eval ..
  · rename_i no
    rw [a.1 i no]
    rfl

omit [DecidablePred T] in
theorem legal_moves {I : Information (Fin n)} (s : I.Strategy G) :
    I.Strategy (inputs z ms G) := by
  constructor
  · intro i hi
    rw [inputs,s.1 _ hi]
    rfl
  · exact fun i hi j o => s.2 i hi j (shrink_scope z ms _ _ o)

def movesBound (n m : Nat) := n + n*(m+n+1)

theorem term_size (T : Mask n) [DecidablePred T] (G σ : Bodies rank n) :
    Small (term z ms T G σ) (movesBound n ms.length) := by
  let localGraph := fun i => (pool z ms).map (decode z (inputs z ms G)
    (fun x => occurs x (σ i)))
  let ts := holes rank n ++ (names n).flatMap localGraph
  refine ⟨ts,?_,?_,?_⟩
  · intro g args m j
    rcases List.mem_append.mp m with l | r
    · obtain ⟨x,h⟩ := List.mem_ofFn.mp l
      cases h
    · obtain ⟨i,h,loc⟩ := List.mem_flatMap.mp r
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨i,h,closed_decode _ _ _
        (closed_pool _ _) loc j⟩)
  · intro i
    rw [term]
    split
    · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨i,mem_names i,
        List.mem_map.mpr ⟨_,in_pool _ _ _,rfl⟩⟩)
    · exact List.mem_append_left _ (hole_mem _)
  · simp only [ts,List.length_append,holes_length,movesBound]
    apply Nat.add_le_add_left
    have b := length_bound (names n) localGraph (ms.length + n + 1)
      (fun i => by simp [localGraph])
    simpa [names] using b

def termsBound (n m : Nat) := m+n+1

omit [DecidablePred T] in
theorem inputs_size (G : Bodies rank n) :
    Small (inputs z ms G) (termsBound n ms.length) :=
  ⟨pool z ms,closed_pool _ _,fun _ => in_pool _ _ _,Nat.le_of_eq (pool_length ..)⟩

end JCA.Designated.DAG
