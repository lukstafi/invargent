import JCA.Designated.Stream

namespace JCA.Designated.Seed
open Certificate

variable {S X : Type} {rank : S → Nat} {n : Nat}

def stages (letters : Nat → List S) (k : Nat) := (List.range (k+1)).flatMap letters

def trees (rank : S → Nat) (letters : Nat → List S) : Nat → List (Tree rank)
  | 0 => []
  | k+1 => trees rank letters k ++ (stages letters k).flatMap fun g =>
    (Decision.tuples (rank g) (fun _ => trees rank letters k)).map (Tree.node g)

variable (letters : Nat → List S)

theorem later {t : Tree rank} {k l} (hit : t ∈ trees rank letters k) (le : k ≤ l) :
    t ∈ trees rank letters l := by
  induction le with
  | refl => exact hit
  | step _ ih => rw [trees]; exact List.mem_append_left _ ih

theorem together {ts : Fin n → Tree rank} (each : ∀ i, ∃ k, ts i ∈ trees rank letters k) :
    ∃ k, ∀ i, ts i ∈ trees rank letters k := by
  let ks := List.ofFn (fun i => (each i).choose)
  exact ⟨ks.foldr max 0,fun i => later letters (each i).choose_spec
    (le_max (List.mem_ofFn.mpr ⟨i,rfl⟩))⟩

theorem trees_full (complete : ∀ s, ∃ k, s ∈ letters k) (t : Tree rank) :
    ∃ k, t ∈ trees rank letters k := by
  induction t with
  | node g args ih =>
    obtain ⟨j,m⟩ := complete g
    obtain ⟨l,h⟩ := together letters ih
    refine ⟨max j l + 1,?_⟩
    rw [trees]
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨g,
      List.mem_flatMap.mpr ⟨j,List.mem_range.mpr (by omega),m⟩,
      List.mem_map.mpr ⟨args,(Decision.mem_tuples ..).mpr
        (fun i => later letters (h i) (Nat.le_max_right ..)),rfl⟩⟩)

def batches (rank : S → Nat) (n : Nat) (k : Nat) : List (Inputs rank n) :=
  Decision.tuples n (fun _ => trees rank letters k)

theorem exhaustive (complete : ∀ s, ∃ k, s ∈ letters k) (g : Inputs rank n) :
    ∃ k, g ∈ batches letters rank n k := by
  obtain ⟨k,h⟩ := together letters (ts := g) fun i => trees_full letters complete (g i)
  exact ⟨k,(Decision.mem_tuples ..).mpr h⟩

def once (ss : List S) (k : Nat) := if k = 0 then ss else []

theorem fixed (ss : List S) (complete : ∀ s, s ∈ ss) (g : Inputs rank n) :
    ∃ k, g ∈ batches (once ss) rank n k :=
  exhaustive _ (fun s => ⟨0,complete s⟩) g

end JCA.Designated.Seed
