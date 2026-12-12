import JCA.Designated.Check

namespace JCA.Designated
open Pattern Certificate

variable {S B I : Type} {rank : S → Nat} {n : Nat} (U T : Mask n)

def variables (n : Nat) (bs : List B) : List (Var n B) :=
  (names n).map Sum.inl ++ bs.map Sum.inr

theorem all_variables {bs : List B} (cover : ∀ b, b ∈ bs) (v : Var n B) :
    v ∈ variables n bs := by
  cases v with
  | inl i => exact List.mem_append_left _ (List.mem_map.mpr ⟨i,mem_names _,rfl⟩)
  | inr b => exact List.mem_append_right _ (List.mem_map.mpr ⟨b,cover _,rfl⟩)

variable [DecidablePred U] [DecidablePred T]

instance retainedDec : DecidablePred (retained U T) :=
  fun _ => by unfold retained; infer_instance

instance trailingSrc : DecidablePred (trailing (B := B) U T).source
  | .inl i => inferInstanceAs (Decidable (retained U T i))
  | .inr _ => isFalse id

instance trailingReads : DecidableRel (trailing (B := B) U T).sees
  | .inr _, _ => isTrue trivial
  | .inl i, .inl j => inferInstanceAs (Decidable (T i ∨ j < i))
  | .inl _, .inr _ => isFalse id

variable [DecidableEq S] [DecidableEq B]

def testTail (bs : List B) (base : Tree rank) (E : Matrix rank n B) :=
  ((trailing U T).solve (variables n bs) base E).isSome

theorem testTail_iff (A : Alphabet rank) (bs : List B) (cover : ∀ b, b ∈ bs)
    (base : Tree rank) (E : Matrix rank n B) : testTail U T bs base E ↔ Trailing U T E :=
  Information.solve_iff _ _ _ _ (all_variables cover) A

variable (R : Read n B) [∀ i, DecidablePred (R i)] (E : Matrix rank n B)

def testWith (w : Witness rank n B) :=
  ((names n).all fun i => if T i then (w i).vars.all fun x => decide (R i x) else true) &&
    valid U (specialized T E w)

theorem testWith_iff (A : Alphabet rank) (w : Witness rank n B) :
    testWith U T R E w ↔ With U T R E w := by
  simp only [testWith,Bool.and_eq_true,List.all_eq_true,mem_names,forall_const,valid_iff U A,
    With,Permitted]
  refine and_congr ?_ Iff.rfl
  constructor
  · intro h i hi x occ
    have test := h i
    rw [if_pos hi,List.all_eq_true] at test
    exact of_decide_eq_true (test x ((mem_vars ..).mpr occ))
  · intro h i
    split
    · rename_i hi
      exact List.all_eq_true.mpr fun x m => decide_eq_true (h i hi _ ((mem_vars ..).mp m))
    · rfl

variable (K : Mask n) [DecidablePred K] (order : Comparison n) [DecidableRel order]
   (mode : Rule) (rows : List I) (D C : I → Constraint rank (Fin n))

def checkTail (bs : List B) (base : Tree rank) :=
  escape U K order mode E && testTail U T bs base E && ordinary rows D C E

theorem checkTail_iff (A : Alphabet rank) (all : ∀ i, i ∈ rows)
    (bs : List B) (cover : ∀ b, b ∈ bs) (base : Tree rank) :
    checkTail U T E K order mode rows D C bs base ↔ TailAnswer U K order T mode D C E := by
  simp only [checkTail,TailAnswer,Bool.and_eq_true,escape_iff U K order A,
    testTail_iff U T A bs cover,ordinary_iff A rows all,and_assoc]

def checkWith (w : Witness rank n B) :=
  escape U K order mode E && testWith U T R E w && ordinary rows D C E

theorem checkWith_iff (A : Alphabet rank) (all : ∀ i, i ∈ rows) (w : Witness rank n B) :
    checkWith U T R E K order mode rows D C w ↔
      Escape U K order mode E ∧ With U T R E w ∧ Answers D C (projects E) := by
  simp only [checkWith,Bool.and_eq_true,escape_iff U K order A,
    testWith_iff U T R E A,ordinary_iff A rows all,and_assoc]

end JCA.Designated
