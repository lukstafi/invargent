import JCA.Designated.Enumerate
import JCA.Designated.Direct

namespace JCA.Designated
open Pattern Certificate

variable {S : Type} {rank : S → Nat} {n : Nat}
  (U K : Mask n) (order : Comparison n) (T : Mask n) (mode : Rule)
  (D C : System rank n) (pub : Comparison n) (priv : Mask n)

instance readsDec {B : Type} [DecidableRel pub] [DecidablePred priv]
    (i : Fin n) : DecidablePred (reads pub priv (B := B) i)
  | .inl j => inferInstanceAs (Decidable (pub i j))
  | .inr _ => inferInstanceAs (Decidable (priv i))

variable [DecidableEq S] [DecidablePred U] [DecidablePred K] [DecidablePred T]
  [DecidableRel order] [DecidableRel pub] [DecidablePred priv]
  (base : Tree rank) (letters : List S)

def single (E : System rank n) :=
  escape U K order mode (embed E) &&
  ordinary [()] (fun _ => D) (fun _ => C) (embed E) &&
  (find U T (reads pub priv) [] base (embed E)).isSome

theorem single_correct (A : Alphabet rank) (E : System rank n) :
    single U K order T mode D C pub priv base E ↔ Single U K order T mode D C pub priv E := by
  rw [single,Bool.and_eq_true,Bool.and_eq_true,escape_iff U K order A,
    ordinary_iff A [()] (fun _ => .head _),find_iff _ _ _ _ _ _ A (fun x => nomatch x)]
  exact ⟨fun ⟨⟨e,a⟩,v⟩ => ⟨e,v,a⟩,fun ⟨e,v,a⟩ => ⟨⟨e,a⟩,v⟩⟩

/-- Leading one-branch synthesis. If the original conclusion itself
    passes, return it directly. Otherwise search public presentations. -/
def leadOne : Option (System rank n) :=
  let test := single U K order T mode D C pub priv base
  if test C then some C else search test letters (limit n (Decision.written D C).nodes.length)

theorem leadOne_sound (A : Alphabet rank) {E}
    (h : leadOne U K order T mode D C pub priv base letters = some E) :
    Single U K order T mode D C pub priv E := by
  apply (single_correct U K order T mode D C pub priv base A E).mp
  rw [leadOne] at h
  split at h
  · cases h
    assumption
  · exact search_sound _ _ h

theorem leadOne_iff (A : Alphabet rank) (all : ∀ s, s ∈ letters)
    (policy : PublicClosed U T pub) :
    (leadOne U K order T mode D C pub priv base letters).isSome ↔
      HasLead U K order T mode (fun _ : Unit => D) (fun _ => C) pub priv := by
  constructor
  · intro h
    obtain ⟨_,e⟩ := Option.isSome_iff_exists.mp h
    exact ⟨_,_,leadOne_sound _ _ _ _ _ _ _ _ _ _ _ A e⟩
  · intro ok
    obtain ⟨E,b,h⟩ := (shallow_iff (Decision.written D C) A policy).mp ok
    rw [leadOne]
    split
    · rfl
    · exact search_complete _ _ all b ((single_correct _ _ _ _ _ _ _ _ _ _ A E).mpr h)

def decideLead (A : Alphabet rank) (all : ∀ s, s ∈ letters)
    (policy : PublicClosed U T pub) :
    Decidable (HasLead U K order T mode (fun _ : Unit => D) (fun _ => C) pub priv) :=
  decidable_of_iff _ (leadOne_iff U K order T mode D C pub priv A.base letters A all policy)

def answer : Option (Matrix rank n Empty × Witness rank n Empty) := do
  let E ← leadOne U K order T mode D C pub priv base letters
  let w ← find U T (reads pub priv) [] base (embed E)
  return (embed E,w)

theorem answer_iff (A : Alphabet rank) (all : ∀ s, s ∈ letters)
    (policy : PublicClosed U T pub) :
    (answer U K order T mode D C pub priv base letters).isSome ↔
      HasLead U K order T mode (fun _ : Unit => D) (fun _ => C) pub priv := by
  rw [← leadOne_iff U K order T mode D C pub priv base letters A all policy,answer]
  cases e : leadOne U K order T mode D C pub priv base letters with
  | none => simp
  | some E =>
    have yes := (find_iff U T (reads pub priv) [] base (embed E) A
      (fun x => nomatch x)).mpr (leadOne_sound _ _ _ _ _ _ _ _ _ _ _ A e).2.1
    obtain ⟨w,h⟩ := Option.isSome_iff_exists.mp yes
    simp [h]

theorem answer_sound (A : Alphabet rank) {E w}
    (h : answer U K order T mode D C pub priv base letters = some (E,w)) :
    Escape U K order mode E ∧ With U T (reads pub priv) E w ∧
      Answers (fun _ : Unit => D) (fun _ => C) (projects E) := by
  obtain ⟨F,e,rest⟩ := Option.bind_eq_some.mp h
  obtain ⟨v,found,eq⟩ := Option.bind_eq_some.mp rest
  cases eq
  obtain ⟨esc,_,rows⟩ := leadOne_sound _ _ _ _ _ _ _ _ _ _ _ A e
  exact ⟨esc,find_sound _ _ _ _ _ _ A (fun x => nomatch x) found,rows⟩

end JCA.Designated
