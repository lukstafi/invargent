import JCA.SampleDAG.Check

namespace JCA.SampleDAG
open Pattern Certificate LinearExamples

variable {S X Y : Type} {rank : S → Nat} {n : Nat}

/-- Retain every written occurrence so the length equals the given
    measure, even when two positions contain the same subtree. -/
def pieces : Pattern rank X → List (Pattern rank X)
  | .hole x => [.hole x]
  | .node g args => .node g args :: (List.ofFn fun i => pieces (args i)).flatten

private theorem mapFn {k : Nat} (f : X → Y) (g : Fin k → X) :
    (List.ofFn g).map f = List.ofFn fun i => f (g i) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.ofFn_succ,List.map_cons,ih,List.ofFn_succ]

theorem pieces_length (p : Pattern rank X) : (pieces p).length = Colouring.size p := by
  induction p with
  | hole => rfl
  | node g args ih =>
    simp only [pieces,List.length_cons,List.length_flatten,mapFn,ih,Colouring.size]

def blank : Pattern rank X → Option X
  | .hole x => some x
  | .node .. => none

theorem blank_pieces (p : Pattern rank X) : (pieces p).filterMap blank = p.vars := by
  induction p with
  | hole => rfl
  | node g args ih =>
    simp only [pieces,List.filterMap_cons,blank,List.filterMap_flatten,mapFn,ih,vars]

theorem pieces_root (p : Pattern rank X) : p ∈ pieces p := by
  cases p <;> simp [pieces]

theorem pieces_closed (p : Pattern rank X) : Closed (pieces p) := by
  induction p with
  | hole x =>
    intro f ys mem
    simp [pieces] at mem
  | node g args ih =>
    intro f ys mem i
    rw [pieces] at mem ⊢
    rcases List.mem_cons.mp mem with eq | h
    · cases eq
      exact .tail _ (List.mem_flatten.mpr
        ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,pieces_root _⟩)
    · obtain ⟨_,sub,h⟩ := List.mem_flatten.mp h
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp sub
      exact .tail _ (List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨j,rfl⟩,ih j h i⟩)

def catalog (e : Fin n → Pattern rank X) := (names n).flatMap fun i => pieces (e i)

theorem catalog_length (e : Fin n → Pattern rank X) :
    (catalog e).length = weight (names n) e := by
  simp only [catalog,List.length_flatMap,pieces_length,weight]

theorem catalog_root (e : Fin n → Pattern rank X) (i : Fin n) : e i ∈ catalog e :=
  List.mem_flatMap.mpr ⟨i,mem_names _,pieces_root _⟩

theorem catalog_closed (e : Fin n → Pattern rank X) : Closed (catalog e) := by
  intro f args h j
  obtain ⟨i,m,h⟩ := List.mem_flatMap.mp h
  exact List.mem_flatMap.mpr ⟨i,m,pieces_closed _ h j⟩

theorem catalog_hole (e : Fin n → Pattern rank X) (i : Fin n) {x} (occ : occurs x (e i)) :
    hole x ∈ catalog e := by
  suffices ∀ p ∈ catalog e, occurs x p → hole x ∈ catalog e from this _ (catalog_root e i) occ
  intro p
  induction p with
  | hole y =>
    intro h o
    exact (show x = y from o).symm ▸ h
  | node g args ih =>
    rintro h ⟨j,o⟩
    exact ih j (catalog_closed e h j) o

end JCA.SampleDAG
