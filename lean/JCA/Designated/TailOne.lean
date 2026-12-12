import JCA.Designated.Slots
import JCA.Decision.Inputs

namespace JCA.Designated
open Pattern Maximal

variable {S I : Type} {rank : S → Nat} {n : Nat}
    (U T K : Mask n) [DecidablePred T] (mode : Rule)

theorem tail_transfer (A : Alphabet rank) (D C : I → Constraint rank (Fin n)) :
    HasTail U K (reflexive U) T mode D C ↔
      HasPrefixAnswer (inputs U T) (fun i => move T (D i)) (fun i => move T (C i)) :=
  (tail_patterns U K (reflexive U) T mode D C A (fun i _ _ => refl U i)).trans
    (transfer U T D C A).symm

variable [DecidableEq S] [DecidablePred U] (letters : List S)
  (base : Tree rank) (D C : Constraint rank (Fin n))

abbrev Extra (n : Nat) := Fin (n+n) ⊕ Empty

/-- Return a tuple on the original public coordinates. -/
def tailTuple : Option (Tuple rank n (Extra n)) := do
  let E ← Decision.run (inputs U T) letters base (move T D) (move T C)
  let μ ← Decision.unify E
  return restrict T (public μ)

def tailOne : Option (Matrix rank n (Extra n)) :=
  (tailTuple U T letters base D C).map present

theorem tailTuple_iff (A : Alphabet rank) (all : ∀ s, s ∈ letters) :
    (tailTuple U T letters base D C).isSome ↔
      HasPrefixAnswer (inputs U T) (fun _ : Unit => move T D) (fun _ => move T C) := by
  rw [← Decision.run_iff _ letters base _ _ all A,tailTuple]
  cases h : Decision.run (inputs U T) letters base (move T D) (move T C) with
  | none => simp
  | some E =>
    obtain ⟨_,_,wins⟩ := (Decision.run_sound _ _ _ _ _ all A h).1 Empty.elim
    have ok := (Decision.unify_iff base E).mpr ⟨_,wins (fun _ => base)⟩
    obtain ⟨_,e⟩ := Option.isSome_iff_exists.mp ok
    simp [e]

theorem tuple_sound (A : Alphabet rank) (all : ∀ s, s ∈ letters)
    {P} (yes : tailTuple U T letters base D C = some P) :
    Fresh U T P ∧ Answers (fun _ : Unit => D) (fun _ => C) (inst P) := by
  obtain ⟨E,h,next⟩ := Option.bind_eq_some.mp yes
  obtain ⟨μ,m,eq⟩ := Option.bind_eq_some.mp next
  cases eq
  obtain ⟨v,a⟩ := Decision.run_sound _ _ _ _ _ all A h
  have rep := projects_mgu (Decision.unify_mgu m)
  have ok : Admissible (inputs U T) (fun _ : Unit => move T D) (fun _ => move T C)
      (inst (public μ)) := ⟨⟨Empty,E,rep,v⟩,by rw [← rep]; exact a⟩
  obtain ⟨fresh,ans⟩ := (admissible_iff A _).mp ok
  exact ⟨restrict_fresh _ _ fresh,(move_answers ..).mp ans⟩

theorem tailOne_iff (A : Alphabet rank) (all : ∀ s, s ∈ letters) :
    (tailOne U T letters base D C).isSome ↔
      HasTail U K (reflexive U) T mode (fun _ : Unit => D) (fun _ => C) := by
  rw [tailOne,Option.isSome_map',tail_transfer U T K mode A]
  exact tailTuple_iff U T letters base D C A all

theorem tailOne_sound (A : Alphabet rank) (all : ∀ s, s ∈ letters)
    {E} (yes : tailOne U T letters base D C = some E) :
    TailAnswer U K (reflexive U) T mode (fun _ : Unit => D) (fun _ => C) E := by
  obtain ⟨P,h,rfl⟩ := Option.map_eq_some'.mp yes
  obtain ⟨f,ans⟩ := tuple_sound U T letters base D C A all h
  exact ⟨present_escape _ _ _ P (fun i _ _ => refl U i) mode,(present_iff U T P A).mpr f,
    by rw [projects_present]; exact ans⟩

end JCA.Designated
