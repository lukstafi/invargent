import JCA.Maximal.Relax

namespace JCA.Maximal.Relax
open Pattern Certificate

variable {S X : Type} {rank : S → Nat} {n : Nat}

def terms : Pattern rank X → List (Pattern rank X)
  | .hole x => [.hole x]
  | .node g args => node g args :: (List.ofFn (fun i => terms (args i))).flatten

theorem root_mem (t : Pattern rank X) : t ∈ terms t := by
  cases t <;> exact .head _

theorem inside {p : Pattern rank (Option X)} (t : Pattern rank X) (h : occurs none p) :
    t ∈ terms (p.sub (plug t)) := by
  induction p with
  | hole u => cases (show none = u from h); exact root_mem _
  | node g args ih =>
    obtain ⟨i,a⟩ := h
    exact .tail _ (List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,ih i a⟩)

theorem used (A : Alphabet rank) (Q : Tuple rank n X) (R : Tuple rank n (Option X))
    (t : Pattern rank X) (eq : ∀ i, (R i).sub (plug t) = Q i)
    (ne : ¬ Above (inst Q) (inst R)) : t ∈ (names n).flatMap (fun i => terms (Q i)) := by
  apply Classical.byContradiction
  intro no
  apply ne
  refine (match_iff A ..).mpr ⟨fun x => hole (some x),?_⟩
  intro i
  rw [← eq,sub_sub]
  refine (congr_sub _ ?_).trans (sub_id _)
  rintro (_|x) h
  · exact (no (List.mem_flatMap.mpr ⟨i,mem_names _,by rw [← eq]; exact inside t h⟩)).elim
  · rfl

variable [DecidableEq S] [DecidableEq X]
attribute [local instance] Decision.termEq

/-- Preserve or cut each occurrence independently. Every cut replaces
    the same t by the same new residual. -/
def choices (t : Pattern rank X) : Pattern rank X → List (Pattern rank (Option X))
  | .hole x => (if hole x = t then [hole none] else []) ++ [hole (some x)]
  | .node g args => (if node g args = t then [hole none] else []) ++
      (Decision.tuples (rank g) (fun i => choices t (args i))).map (node g)

theorem cut (t : Pattern rank X) : hole none ∈ choices t t := by
  cases t <;> rw [choices,if_pos rfl] <;> exact .head _

theorem choices_iff (t : Pattern rank X) (q : Pattern rank X) (p : Pattern rank (Option X)) :
    p ∈ choices t q ↔ p.sub (plug t) = q := by
  constructor
  · intro m
    induction q generalizing p with
    | hole x =>
      rw [choices] at m
      split at m
      · rename_i eq
        rcases List.mem_cons.mp m with rfl | h
        · exact eq.symm
        · cases List.mem_singleton.mp h; rfl
      · cases List.mem_singleton.mp m; rfl
    | node g args ih =>
      rw [choices] at m
      rcases List.mem_append.mp m with stop | keep
      · split at stop
        · rename_i eq
          cases List.mem_singleton.mp stop
          exact eq.symm
        · contradiction
      · obtain ⟨ps,h,rfl⟩ := List.mem_map.mp keep
        rw [sub]
        exact congrArg (node g) (funext fun i => ih i _ ((Decision.mem_tuples ..).mp h i))
  · rintro rfl
    induction p with
    | hole u =>
      cases u with
      | none => exact cut _
      | some x => exact List.mem_append_right _ (.head _)
    | node g ps ih =>
      rw [sub,choices]
      exact List.mem_append_right _ (List.mem_map.mpr ⟨ps,(Decision.mem_tuples ..).mpr ih,rfl⟩)

def neighbors (Q : Tuple rank n X) : List (Tuple rank n (Option X)) :=
  let targets := Decision.distinct ((names n).flatMap fun i => terms (Q i))
  targets.flatMap fun t => Decision.tuples n (fun i => choices t (Q i))

theorem above (A : Alphabet rank) {Q : Tuple rank n X} {R}
    (mem : R ∈ neighbors Q) : Above (inst R) (inst Q) := by
  obtain ⟨t,_,h⟩ := List.mem_flatMap.mp mem
  exact (match_iff A ..).mpr ⟨plug t,fun i =>
    (choices_iff ..).mp ((Decision.mem_tuples ..).mp h i)⟩

theorem local_step {Y : Type} (A : Alphabet rank) (P : Tuple rank n Y) (Q : Tuple rank n X)
    (up : Above (inst P) (inst Q)) (strict : ¬ Above (inst Q) (inst P)) :
    ∃ R ∈ neighbors Q, Above (inst P) (inst R) ∧ ¬ Above (inst Q) (inst R) := by
  obtain ⟨R,t,eq,hi,ne⟩ := step A P Q up strict
  exact ⟨R,List.mem_flatMap.mpr ⟨t,(Decision.mem_distinct ..).mpr (used A Q R t eq ne),
    (Decision.mem_tuples ..).mpr fun i => (choices_iff ..).mpr (eq i)⟩,hi,ne⟩

end JCA.Maximal.Relax
