import JCA.Designated.Unused

namespace JCA.Designated
open Pattern Decision

variable {S X B I : Type} {rank : S → Nat} {n : Nat}

theorem enumerated {p : Pattern rank X} {ss : List S} {xs : List X}
    (symbols : Marks.UsesOnly ss p) (vars : ∀ x, occurs x p → x ∈ xs)
    {k} (depth : Within k p) : p ∈ terms rank ss xs k := by
  induction k generalizing p with
  | zero => contradiction
  | succ k ih =>
    rw [terms]
    cases p with
    | hole x => exact List.mem_append_left _ (List.mem_map.mpr ⟨_,vars x rfl,rfl⟩)
    | node g args =>
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨g,symbols.1,List.mem_map.mpr
        ⟨args,(mem_tuples ..).mpr (fun i => ih (symbols.2 i)
          (fun x h => vars x ⟨i,h⟩) (depth i)),rfl⟩⟩)

variable (U T : Mask n) [DecidablePred T] (R : Read n B)
  (E : Matrix rank n B)

theorem with_congr {w v} (eq : ∀ i, T i → w i = v i) (ok : With U T R E w) :
    With U T R E v := by
  have same : replace T w = replace T v := by
    funext x
    cases x with
    | inl i =>
      rw [replace,replace]
      split
      · exact eq i (by assumption)
      · rfl
    | inr => rfl
  refine ⟨fun i hi x h => ok.1 i hi x (by rw [eq i hi]; exact h),?_⟩
  rw [specialized,← same]
  exact ok.2

variable [DecidableEq S] [DecidableEq B] (base : Tree rank) [∀ i, DecidablePred (R i)]

def choices (i : Fin n) :=
  (Designated.variables n (Maximal.privateNames E)).filter fun x => decide (R i x)

def candidates : List (Witness rank n B) :=
  tuples n fun i => if T i then
    terms rank (alphabet base E) (choices R E i) (bound base E)
    else [hole (.inl i)]

theorem complete (A : Alphabet rank) (h : Leading U T R E) :
    ∃ w ∈ candidates T R E base, With U T R E w := by
  have rest := (restricted_iff U T R E base).mpr h
  obtain ⟨w,ok,short⟩ := small base A rest
  have orig : With U T R E w := ⟨fun i hi x o => (ok.1 i hi x o).1,ok.2⟩
  let v := fun i => if T i then w i else hole (.inl i)
  refine ⟨v,(mem_tuples ..).mpr ?_,with_congr U T R E (fun i hi => (if_pos hi).symm) orig⟩
  intro i
  unfold v
  split
  · rename_i hi
    refine enumerated (short i).2 ?_ ((height_iff ..).mpr (short i).1)
    intro x occ
    obtain ⟨read,visible⟩ := ok.1 i hi x occ
    exact List.mem_filter.mpr ⟨all_visible E x visible,decide_eq_true read⟩
  · exact .head _

variable [DecidablePred U]

/-- Decide whether any simultaneous replacements work on this supplied
    matrix. The constructor and private alphabets need not be finite. -/
def synthesize := (candidates T R E base).find? (testWith U T R E)

theorem synthesize_iff (A : Alphabet rank) :
    (synthesize U T R E base).isSome ↔ Leading U T R E := by
  constructor
  · intro hit
    obtain ⟨w,h⟩ := Option.isSome_iff_exists.mp hit
    exact ⟨w,(testWith_iff U T R E A w).mp (List.find?_some h)⟩
  · intro ok
    obtain ⟨w,m,h⟩ := complete U T R E base A ok
    rw [Option.isSome_iff_ne_none,synthesize]
    exact fun miss => List.find?_eq_none.mp miss w m ((testWith_iff U T R E A w).mpr h)

variable (K : Mask n) [DecidablePred K] (order : Comparison n) [DecidableRel order]
   (mode : Rule) (rows : List I) (D C : I → Constraint rank (Fin n))

def checkLead := escape U K order mode E && (synthesize U T R E base).isSome &&
  ordinary rows D C E

theorem checkLead_iff (A : Alphabet rank) (all : ∀ i, i ∈ rows) :
    checkLead U T R E base K order mode rows D C ↔ LeadAnswer U K order T mode D C R E := by
  simp only [checkLead,Bool.and_eq_true,escape_iff U K order A,synthesize_iff U T R E base A,
    ordinary_iff A rows all,and_assoc,LeadAnswer]

end JCA.Designated
