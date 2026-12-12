import JCA.FixedSamples.Quartic

namespace JCA.FixedSamples
open Pattern Programs LinearExamples
variable {S X B : Type} {rank : S → Nat}

def blank : Pattern rank B → List B
  | .hole x => [x]
  | .node .. => []

theorem blank_eq (only : ∀ s, rank s = 0) (p : Pattern rank B) :
    blank p = p.vars := by
  cases p with
  | hole => rfl
  | node a args =>
    have nil : (List.ofFn fun i => (args i).vars) = [] :=
      List.eq_nil_of_length_eq_zero (by rw [List.length_ofFn,only])
    rw [vars,nil]
    rfl

variable [DecidableEq B]

def noRepeat : List B → Bool
  | [] => true
  | x :: xs => !decide (x ∈ xs) && noRepeat xs

theorem noRepeat_iff (xs : List B) : noRepeat xs ↔ xs.Nodup := by
  induction xs <;> simp_all [noRepeat]

def independent (xs : Roster X) (es : Samples rank X B) : Bool :=
  es.all fun e => noRepeat (xs.items.flatMap fun x => blank (e x))

theorem independent_iff (only : ∀ s, rank s = 0) (xs : Roster X) (es : Samples rank X B) :
    independent xs es ↔ Independent xs.items es := by
  simp only [independent,List.all_eq_true,noRepeat_iff,blank_eq only,
    Independent,Restricted.Linear]

variable [DecidableEq X] [DecidableEq S] (ss : Roster S) (xs : Roster X)
    (D C : Constraint rank X) (es : Samples rank X B)

/-- A repeated blank in one sample puts the question outside this
    fragment. The same name in two different samples is permitted. -/
def guarded : Option Bool :=
  if independent xs es then some (solve ss xs D C es) else none

theorem guarded_none (only : ∀ s, rank s = 0) :
    guarded ss xs D C es = none ↔ ¬Independent xs.items es := by
  simp [guarded,independent_iff only]

theorem guarded_iff (only : ∀ s, rank s = 0) (base : Tree rank) :
    guarded ss xs D C es = some true ↔ Independent xs.items es ∧ Plain D C es := by
  unfold guarded
  split
  · rename_i h
    have linear := (independent_iff only xs es).mp h
    simp only [Option.some.injEq,solve_iff _ _ _ _ _ only base linear,and_iff_right linear]
  · rename_i h
    simp [mt (independent_iff only xs es).mpr h]

end JCA.FixedSamples
