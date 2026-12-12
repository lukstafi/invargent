import JCA.Decision.Compare
import JCA.Certificate.Volume

namespace JCA.Decision
open Pattern Certificate

variable {S X : Type} {rank : S → Nat} {n : Nat}

def termEq [DecidableEq S] [DecidableEq X] : DecidableEq (Pattern rank X) :=
  fun p q =>
    match h : compareTerms p q with
    | .same => .isTrue (by have a := compare_spec p q; rw [h] at a; exact a)
    | .clash | .bind _ => .isFalse (by intro e; rw [e,compare_refl] at h; contradiction)

section Distinct
variable [DecidableEq X]

def distinct : List X → List X
  | [] => []
  | x :: xs => if x ∈ xs then distinct xs else x :: distinct xs

@[simp] theorem mem_distinct (x : X) (xs : List X) : x ∈ distinct xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [distinct]
  | cons y ys ih =>
    rw [distinct]
    split
    · rename_i mem
      rw [ih,List.mem_cons]
      exact ⟨Or.inr,fun h => h.elim (fun e => e.symm ▸ mem) id⟩
    · simp [ih]

theorem distinct_nodup (xs : List X) : (distinct xs).Nodup := by
  induction xs with
  | nil => simp [distinct]
  | cons x xs ih =>
    rw [distinct]
    split <;> simp_all

theorem minimal {xs ys : List X} (h : xs.Nodup) (sub : ∀ x ∈ xs, x ∈ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨fresh,t⟩ := List.nodup_cons.mp h
    have mem := sub x (.head _)
    have le := ih (ys := ys.erase x) t (by
      intro y m
      exact (List.mem_erase_of_ne (show y ≠ x from fun e => fresh (e ▸ m))).mpr
        (sub y (.tail _ m)))
    rw [List.length_erase_of_mem mem] at le
    have pos := List.length_pos_of_mem mem
    rw [List.length_cons]
    omega

end Distinct

def raw (E : Constraint rank (Fin n)) :=
  E.flatMap fun e => full e.lhs ++ full e.rhs

theorem raw_closed (E : Constraint rank (Fin n)) : Closed (raw E) := by
  intro g args mem i
  obtain ⟨e,m,s⟩ := List.mem_flatMap.mp mem
  refine List.mem_flatMap.mpr ⟨e,m,?_⟩
  rcases List.mem_append.mp s with left | right
  · exact List.mem_append_left _ (closed_full e.lhs left i)
  · exact List.mem_append_right _ (closed_full e.rhs right i)

theorem raw_contains (E : Constraint rank (Fin n)) : Contains (raw E) E := by
  intro e m
  exact ⟨List.mem_flatMap.mpr ⟨e,m,List.mem_append_left _ (full_root _)⟩,
    List.mem_flatMap.mpr ⟨e,m,List.mem_append_right _ (full_root _)⟩⟩

theorem contains_full {ts : List (Term rank n)} (closed : Closed ts) {p : Term rank n}
    (mem : p ∈ ts) : ∀ t ∈ full p, t ∈ ts := by
  induction p with
  | hole x => simpa [full]
  | node g args ih =>
    intro t m
    rw [full] at m
    rcases List.mem_cons.mp m with rfl | h
    · exact mem
    obtain ⟨s,ms,m⟩ := List.mem_flatten.mp h
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ms
    exact ih i (closed mem i) t m

theorem raw_least {E : Constraint rank (Fin n)} {ts : List (Term rank n)}
    (closed : Closed ts) (ok : Contains ts E) : ∀ t ∈ raw E, t ∈ ts := by
  intro t mem
  obtain ⟨e,m,s⟩ := List.mem_flatMap.mp mem
  exact (List.mem_append.mp s).elim (contains_full closed (ok e m).1 t)
    (contains_full closed (ok e m).2 t)

variable [DecidableEq S] (D C : Constraint rank (Fin n))
attribute [local instance] termEq

/-- Compute the graph used in the certificate bound without a graph
    or sharing annotations supplied by the caller. -/
def written : Written D C where
  nodes := distinct (raw (D ++ C))
  closed := by
    intro g args mem i
    rw [mem_distinct] at mem ⊢
    exact raw_closed _ mem i
  premise := by
    intro e m
    simp only [mem_distinct]
    exact raw_contains (D ++ C) e (List.mem_append_left _ m)
  goal := by
    intro e m
    simp only [mem_distinct]
    exact raw_contains (D ++ C) e (List.mem_append_right _ m)

theorem written_least (W : Written D C) : (written D C).nodes.length ≤ W.nodes.length := by
  apply minimal (distinct_nodup _)
  intro t mem
  rw [mem_distinct] at mem
  refine raw_least W.closed ?_ t mem
  intro e m
  exact (List.mem_append.mp m).elim (W.premise e) (W.goal e)

end JCA.Decision
