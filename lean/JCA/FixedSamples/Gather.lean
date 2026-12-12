import JCA.FixedSamples.Space

namespace JCA.FixedSamples
open DAG

variable {I V T : Type} (domain : Space T)
    (choices : I → List V) (event : V → T → Bool)

/-- A row records which events have occurred. Always list the events
    in domain order so that comparing two rows is just list equality. -/
def summary (xs : List I) (f : I → V) :=
  domain.list.filter (fun t => xs.any fun i => event (f i) t)

theorem mem_summary (xs : List I) (f : I → V) (t : T) :
    t ∈ summary domain event xs f ↔ ∃ i ∈ xs, event (f i) t := by
  simp [summary,domain.complete,List.any_eq_true]

variable [DecidableEq T]

def insert (v : V) (row : List T) :=
  domain.list.filter (fun t => event v t || decide (t ∈ row))

def advance (options : List V) (table : List (List T)) :=
  Decision.distinct (options.flatMap fun v => table.map (insert domain event v))

def gather : List I → List (List T)
  | [] => [[]]
  | i :: xs => advance domain event (choices i) (gather xs)

theorem mem_advance (options : List V) (table : List (List T)) (row : List T) :
    row ∈ advance domain event options table ↔
      ∃ v ∈ options, ∃ r ∈ table, insert domain event v r = row := by
  simp [advance,List.mem_flatMap]

theorem insert_summary (i : I) (xs : List I) (f : I → V) :
    insert domain event (f i) (summary domain event xs f) = summary domain event (i::xs) f := by
  apply List.filter_congr
  intro t _
  apply Bool.eq_iff_iff.mpr
  simp [summary,domain.complete,List.any_cons,List.any_eq_true]

theorem gather_iff [DecidableEq I] [Nonempty V] (xs : List I) (nd : xs.Nodup) (row : List T) :
    row ∈ gather domain choices event xs ↔
      ∃ f, (∀ i ∈ xs, f i ∈ choices i) ∧ summary domain event xs f = row := by
  induction xs generalizing row with
  | nil =>
    simp [gather,summary,eq_comm]
    rw [List.filter_eq_nil_iff.mpr (by simp)]
  | cons i xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    rw [gather,mem_advance]
    constructor
    · rintro ⟨v,ok,r,hit,rfl⟩
      obtain ⟨f,good,rfl⟩ := (ih tail r).mp hit
      let g := fun j => if j = i then v else f j
      have here : g i = v := if_pos rfl
      have there (j) (h : j ∈ xs) : g j = f j := if_neg (fun eq : j = i => fresh (eq ▸ h))
      refine ⟨g,?_,?_⟩
      · intro j hj
        rcases List.mem_cons.mp hj with rfl|h
        · rwa [here]
        · rw [there j h]
          exact good _ h
      · have same : summary domain event xs g = summary domain event xs f := by
          apply List.filter_congr
          intro t _
          apply Bool.eq_iff_iff.mpr
          simp only [List.any_eq_true]
          exact exists_congr fun j => and_congr_right fun h => by rw [there j h]
        rw [← insert_summary,here,same]
    · rintro ⟨f,good,rfl⟩
      exact ⟨_,good i (.head _),_,(ih tail _).mpr
        ⟨f,fun _ m => good _ (.tail _ m),rfl⟩,insert_summary ..⟩

end JCA.FixedSamples
