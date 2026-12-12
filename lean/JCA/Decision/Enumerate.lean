import JCA.Certificate.Written

namespace JCA.Decision
open Pattern Certificate
variable {S X : Type} {rank : S → Nat} {n : Nat}

/-- A product of finite lists, one list for each position. -/
def tuples : (k : Nat) → (Fin k → List X) → List (Fin k → X)
  | 0, _ => [Fin.elim0]
  | k+1, choices =>
    let rest := tuples k (fun i => choices i.succ)
    (choices 0).flatMap fun x => rest.map fun xs => Fin.cases x xs

@[simp] theorem mem_tuples (choices : Fin n → List X) (f : Fin n → X) :
    f ∈ tuples n choices ↔ ∀ i, f i ∈ choices i := by
  induction n with
  | zero =>
    exact ⟨fun _ i => Fin.elim0 i,fun _ => List.mem_singleton.mpr
      (funext fun i => Fin.elim0 i)⟩
  | succ n ih =>
    rw [tuples,List.mem_flatMap]
    constructor
    · rintro ⟨x,mx,t⟩
      obtain ⟨xs,m,rfl⟩ := List.mem_map.mp t
      intro i
      cases i using Fin.cases with
      | zero => exact mx
      | succ j => exact (ih _ _).mp m j
    · intro h
      refine ⟨f 0,h 0,List.mem_map.mpr ⟨fun i => f i.succ,
        (ih _ _).mpr (fun i => h i.succ),?_⟩⟩
      funext i
      cases i using Fin.cases <;> rfl

/-- Holes count as leaves of height one. An empty variable list gives
    just the ground terms. -/
def terms (rank : S → Nat) (letters : List S) (vars : List X) :
    Nat → List (Pattern rank X)
  | 0 => []
  | k+1 =>
    vars.map hole ++ letters.flatMap fun g =>
      (tuples (rank g) (fun _ => terms rank letters vars k)).map (node g)

def Within : Nat → Pattern rank X → Prop
  | 0, _ => False
  | _+1, .hole _ => True
  | k+1, .node _ args => ∀ i, Within k (args i)

variable {letters : List S} {vars : List X} {k : Nat}

theorem mem_terms (all : ∀ s, s ∈ letters) (p : Pattern rank X) :
    p ∈ terms rank letters vars k ↔ Within k p ∧ ∀ x, occurs x p → x ∈ vars := by
  induction k generalizing p with
  | zero => simp [terms,Within]
  | succ k ih =>
    rw [terms,List.mem_append,List.mem_map,List.mem_flatMap]
    cases p with
    | hole x => simp [Within,occurs]
    | node g args =>
      constructor
      · rintro (⟨_,_,h⟩ | ⟨f,_,h⟩)
        · contradiction
        obtain ⟨ys,m,e⟩ := List.mem_map.mp h
        cases e
        have a := (mem_tuples _ _).mp m
        exact ⟨fun i => ((ih _).mp (a i)).1,
          fun x ⟨i,o⟩ => ((ih _).mp (a i)).2 x o⟩
      · rintro ⟨depth,uses⟩
        exact .inr ⟨g,all g,List.mem_map.mpr ⟨args,(mem_tuples _ _).mpr
          (fun i => (ih _).mpr ⟨depth i,fun x m => uses x ⟨i,m⟩⟩),rfl⟩⟩

theorem within_eval {p : Pattern rank X} {η : X → Tree rank} (d : (p.eval η).depth ≤ k) :
    Within k p := by
  induction k generalizing p with
  | zero =>
    cases eq : p.eval η with
    | node => rw [eq,Tree.depth] at d; omega
  | succ k ih =>
    cases p with
    | hole => trivial
    | node g args =>
      intro i
      exact ih (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le
        (Tree.shallower (g := g) (fun j => (args j).eval η) i) d))

def height : Pattern rank X → Nat
  | .hole _ => 1
  | .node _ args => (List.ofFn (fun i => height (args i))).foldr max 0 + 1

theorem height_iff (p : Pattern rank X) : Within k p ↔ height p ≤ k := by
  induction k generalizing p with
  | zero => cases p <;> simp [Within,height]
  | succ k ih =>
    cases p with
    | hole => simp [Within,height]
    | node g args =>
      simp only [Within,height,Nat.succ_le_succ_iff,ih]
      constructor
      · intro each
        apply max_le
        intro v mv
        obtain ⟨i,rfl⟩ := List.mem_ofFn.mp mv
        exact each i
      · intro le i
        exact Nat.le_trans (le_max (List.mem_ofFn.mpr ⟨i,rfl⟩)) le

variable (U : Fin n → Prop) [DecidablePred U]

def earlier (j : Fin n) := (names n).filter fun i => decide (U i ∧ i < j)

@[simp] theorem mem_earlier (i j : Fin n) : i ∈ earlier U j ↔ U i ∧ i < j := by
  simp [earlier]

/-- Generate only prefix-legal tuples. Inputs are copied. An output
    can only mention preceding inputs. -/
def strategies (rank : S → Nat) (letters : List S) (k : Nat) : List (Bodies rank n) :=
  tuples n (fun j => if U j then [hole j] else terms rank letters (earlier U j) k)

theorem mem_strategies (all : ∀ s, s ∈ letters) {B : Bodies rank n} :
    B ∈ strategies U rank letters k ↔
      Strategy U B ∧ ∀ j, ¬ U j → Within k (B j) := by
  rw [strategies,mem_tuples]
  constructor
  · intro each
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro i h
      simpa [h] using each i
    · intro j h i occ
      have m := each j
      rw [if_neg h,mem_terms all] at m
      exact (mem_earlier ..).mp (m.2 i occ)
    · intro j h
      have m := each j
      rw [if_neg h,mem_terms all] at m
      exact m.1
  · rintro ⟨scope,depth⟩ j
    split
    · exact List.mem_singleton.mpr (scope.1 _ (by assumption))
    · rename_i hj
      exact (mem_terms all _).mpr ⟨depth j hj, fun i h =>
        (mem_earlier ..).mpr (scope.2 j hj i h)⟩

end JCA.Decision
