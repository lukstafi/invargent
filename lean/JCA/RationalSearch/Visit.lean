import JCA.RationalSearch.Fast

namespace JCA.RationalSearch
variable {V W T : Type}

theorem first_flat (xs : List V) (f : V → List W) (act : W → Option T) :
    (xs.flatMap f).findSome? act = xs.findSome? fun x => (f x).findSome? act := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons,List.findSome?_append,ih,List.findSome?_cons]
    cases (f x).findSome? act <;> rfl

/-- Generate arrays one at a time, returning on the first success
    without materializing the entire product. -/
def visit (vs : List V) : (n : Nat) → ((Fin n → V) → Option T) → Option T
  | 0, act => act Fin.elim0
  | k+1, act => vs.findSome? fun v => visit vs k fun tail => act (Fin.cases v tail)

theorem visit_eq (vs : Cover V) (n : Nat) (act : (Fin n → V) → Option T) :
    visit vs.items n act = (arrays n vs).items.findSome? act := by
  induction n with
  | zero =>
    simp only [arrays,Decision.tuples,visit,List.findSome?_cons]
    cases act Fin.elim0 <;> rfl
  | succ k ih =>
    simp only [visit,arrays,Decision.tuples,first_flat,List.findSome?_map]
    exact congrArg (List.findSome? · vs.items) (funext fun v => ih _)

variable {S X : Type} {rank : S → Nat} [DecidableEq S] [DecidableEq X]
    (ss : Cover S) (xs : Cover X) (A : Alphabet S) (D C : Bool → Constraint rank X)

def tryStage (n : Nat) : Option (Constraint rank (X ⊕ (Fin n ⊕ Fin n))) :=
  let choices := (range n).sum (layers rank ss n)
  let system := fun t : Trial rank X n => Rational.Presentation.system xs.items (present t)
  let winner := visit (range n).items xs.items.length fun names =>
    let root := fun x => names ⟨xs.number x,xs.number_lt x⟩
    visit choices.items n fun states =>
      Option.guard (fun t => fastVerify A D C (system t)) (root,states)
  winner.map system

theorem tryStage_eq (n : Nat) : tryStage ss xs A D C n = stage ss xs D C n := by
  rw [← fastStage_eq A]
  simp only [tryStage,visit_eq,fastStage,trials,tables,first_flat,
    List.findSome?_map,List.find?_eq_findSome?_guard]
  rfl

end JCA.RationalSearch
