import JCA.SampleDAG.Encode

namespace JCA.SampleDAG
open LinearExamples
open DAG (Problem Mask universal)
open Certificate (names)

variable {S X : Type} {rank : S → Nat} {n m k w r : Nat}
    {Q : Problem rank n w} {D C : Constraint rank (Fin n)}
    {es : Samples rank (Fin n) X}

def mass (rows : List (Sample rank n)) := (rows.map Sample.size).sum

variable [DecidableEq S]

/-- One common tuple, tested against the implication and against the
    examples. The sample mass bounds the extra parameter namespace. -/
def Admits (u : Mask n) (Q : Problem rank n w) (rows : List (Sample rank n)) (r : Nat) :=
  ∃ k, k ≤ bound n w (mass rows) r ∧
    ∃ B : Scheme rank n (n + mass rows) k, check u Q rows B

variable [DecidableEq X]

theorem mass_encode (es : Samples rank (Fin n) X) :
    mass (es.map encode) = volume (names n) es := by
  simp only [mass,List.map_map,Function.comp_def,encode_size,volume]

/-- Soundness does not need linearity or a bound on the candidate. -/
theorem check_sound (A : Alphabet rank) {u : Mask n} (rep : Q.Represents D C)
    {B : Scheme rank n m k} (ok : check u Q (es.map encode) B) :
    Prefix (universal u) D C es := by
  have ord := (check_ordered A ok).2
  have sol : B.Realizes (fun i => ord.expand (B.roots.get i)) := ⟨_,ord.denotes,fun _ => rfl⟩
  obtain ⟨fr,act,cov⟩ := (check_iff A u rep sol encode (represents_encode A.base) es).mp ok
  exact (prefix_iff A _ _ _ _).mpr
    ⟨_,_,fr,fun _ => (checks_iff A _ _ _).mp act,cov⟩

theorem certificate (A : Alphabet rank) (arity : ∀ g, rank g ≤ r)
    (u : Mask n) (rep : Q.Represents D C) (nd : Independent (names n) es) :
    Prefix (universal u) D C es ↔ Admits u Q (es.map encode) r := by
  constructor
  · intro yes
    obtain ⟨W,len⟩ := rep.written
    obtain ⟨P,fr,ok,cov,small⟩ := (LinearExamples.certificate A arity _ W nd).mp yes
    rw [len] at small
    obtain ⟨k,le,B,sol⟩ := Scheme.has_scheme small
    rw [Admits,mass_encode]
    exact ⟨k,le,B,(check_iff A u rep sol encode (represents_encode A.base) es).mpr ⟨fr,ok,cov⟩⟩
  · rintro ⟨_,_,_,h⟩
    exact check_sound A rep h

def question (D C : Constraint rank (Fin n)) := DAG.encodeProblem (Decision.written D C)

theorem represents_question (D C : Constraint rank (Fin n)) : (question D C).Represents D C :=
  DAG.represents_encode _

theorem raw_certificate (A : Alphabet rank) (arity : ∀ g, rank g ≤ r)
    (U : Fin n → Prop) [DecidablePred U] (D C : Constraint rank (Fin n))
    (nd : Independent (names n) es) :
    Prefix U D C es ↔ Admits (DAG.mask U) (question D C) (es.map encode) r := by
  simpa only [DAG.universal_mask] using
    certificate A arity (DAG.mask U) (represents_question D C) nd

theorem plain_certificate (A : Alphabet rank) (arity : ∀ g, rank g ≤ r)
    (D C : Constraint rank (Fin n)) (nd : Independent (names n) es) :
    Plain D C es ↔ Admits (DAG.mask (fun _ => False)) (question D C) (es.map encode) r :=
  (plain_iff A _ _ _).trans (raw_certificate A arity _ D C nd)

end JCA.SampleDAG
