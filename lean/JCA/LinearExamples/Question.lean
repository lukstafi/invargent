import JCA.LinearExamples.Scan
import JCA.Constants.Distinct

namespace JCA.LinearExamples
open Pattern Restricted Certificate
variable {S X B H : Type} {rank : S → Nat} {n : Nat}

abbrev Samples (rank : S → Nat) (X B : Type) := List (X → Pattern rank B)

/-- Each example can choose its own assignment, including for any
    blank names that also occur in another example. -/
def Covers (es : Samples rank X B) (R : Relation rank X) :=
  ∀ e ∈ es, ∃ v, R v ∧ inst e v

def Ordinary (D C : Constraint rank X) (R : Relation rank X) :=
  Answers (fun _ : Unit => D) (fun _ => C) R

def Plain (D C : Constraint rank X) (es : Samples rank X B) :=
  ∃ (H : Type) (E : Constraint rank (X ⊕ H)), Ordinary D C (projects E) ∧ Covers es (projects E)

def Prefix (U : Fin n → Prop) (D C : Constraint rank (Fin n)) (es : Samples rank (Fin n) B) :=
  ∃ (H : Type) (E : Constraint rank (Fin n ⊕ H)),
    Valid U E ∧ Ordinary D C (projects E) ∧ Covers es (projects E)

def Independent (xs : List X) (es : Samples rank X B) :=
  ∀ e ∈ es, Linear xs e

def weight (xs : List X) (e : X → Pattern rank B) :=
  (xs.map (fun x => Colouring.size (e x))).sum

def volume (xs : List X) (es : Samples rank X B) := (es.map (weight xs)).sum

def coords (n : Nat) : Programs.Roster (Fin n) :=
  ⟨names n,mem_names,Constants.nodup_ofFn fun _ _ e => e⟩

theorem prefix_iff (A : Alphabet rank) (U : Fin n → Prop)
    (D C : Constraint rank (Fin n)) (es : Samples rank (Fin n) B) :
    Prefix U D C es ↔ ∃ (H : Type) (P : Fin n → Pattern rank H),
      Fresh U P ∧ Ordinary D C (inst P) ∧ Covers es (inst P) := by
  constructor
  · rintro ⟨H,E,v,h,m⟩
    obtain ⟨a,sat,_⟩ := (h ()).1
    obtain ⟨P,pres⟩ := presents_of_sat sat
    have test := presentation_criterion U P A
    rw [pres.eq] at h m
    exact ⟨_,P,test.2.mp (test.1.mp ⟨_,_,pres,v⟩),h,m⟩
  · rintro ⟨H,P,r,h,m⟩
    refine ⟨H,presentation U P,presentation_valid U P r,?_⟩
    rw [(presentation_exact U P).eq]
    exact ⟨h,m⟩

theorem plain_iff (A : Alphabet rank) (D C : Constraint rank (Fin n))
    (es : Samples rank (Fin n) B) :
    Plain D C es ↔ Prefix (fun _ => False) D C es := by
  constructor
  · rintro ⟨H,E,h,m⟩
    obtain ⟨a,sat,_⟩ := (h ()).1
    obtain ⟨P,pres⟩ := presents_of_sat sat
    rw [pres.eq] at h m
    exact (prefix_iff A _ _ _ _).mpr ⟨_,P,fun _ no => no.elim,h,m⟩
  · rintro ⟨H,E,_,h,m⟩
    exact ⟨H,E,h,m⟩

end JCA.LinearExamples
