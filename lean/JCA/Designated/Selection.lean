import JCA.Designated.Cover
import JCA.Designated.One

namespace JCA.Designated.Seed
open Pattern Certificate

variable {S I X : Type} {rank : S → Nat} {n : Nat}
    (U K : Mask n) (order : Comparison n) (T : Mask n) [DecidablePred T] (mode : Rule)
    (D C : I → System rank n) (pub : Comparison n) (priv : Mask n)

/-- A property of a public relation. Escape and validity must belong
    to a single presentation of that relation. -/
def Admits (P : Maximal.Public rank n) :=
  ∃ (B : Type) (E : Matrix rank n B), projects E = P ∧
    LeadAnswer U K order T mode D C (reads pub priv) E

variable [DecidableEq S] [DecidableEq X]
    [DecidablePred U] [DecidablePred K] [DecidableRel order] [DecidableRel pub]
    [DecidablePred priv] (rows : List I) (a : Tree rank) (Q : Maximal.Tuple rank n X)
    (packing : Packing rank)

def includes {B : Type} [DecidableEq B] (E : Matrix rank n B) : Bool :=
  match Decision.unify E with
  | some μ => Maximal.covers a (Maximal.public μ) Q
  | none => false

theorem includes_iff {B : Type} [DecidableEq B] (A : Alphabet rank)
    (E : Matrix rank n B) :
    includes a Q E = true ↔ Maximal.Above (projects E) (inst Q) := by
  rw [includes]
  split
  · rename_i μ h
    rw [Maximal.projects_mgu (Decision.unify_mgu h)]
    exact Maximal.covers_iff A _ _ _
  · rename_i h
    refine ⟨fun no => by contradiction,?_⟩
    intro above
    obtain ⟨_,s⟩ := above (sample a Q) ⟨fun _ => a,fun _ => rfl⟩
    have bad := (Decision.unify_iff a E).mpr ⟨_,s⟩
    rw [h] at bad
    contradiction

def accept (E : Matrix rank n (Fin (Maximal.width Q))) : Bool :=
  includes a Q E &&
  escape U K order mode E &&
  ordinary rows D C E &&
  (find U T (reads pub priv) (names _) a E).isSome

theorem accept_iff (A : Alphabet rank) (all : ∀ i, i ∈ rows) (E) :
    accept U K order T mode D C pub priv rows a Q E ↔
      LeadAnswer U K order T mode D C (reads pub priv) E ∧
      Maximal.Above (projects E) (inst Q) := by
  simp only [accept,Bool.and_eq_true,includes_iff a Q A,escape_iff U K order A,
    ordinary_iff A rows all,find_iff U T (reads pub priv) (names _) a E A mem_names]
  exact ⟨fun ⟨⟨⟨b,s⟩,r⟩,v⟩ => ⟨⟨s,v,r⟩,b⟩,fun ⟨⟨s,v,r⟩,b⟩ => ⟨⟨⟨b,s⟩,r⟩,v⟩⟩

def pool :=
  (candidates U K order T mode a Q packing).filter (accept U K order T mode D C pub priv rows a Q)

theorem pool_sound (A : Alphabet rank) (all : ∀ i, i ∈ rows)
    {E} (m : E ∈ pool U K order T mode D C pub priv rows a Q packing) :
    LeadAnswer U K order T mode D C (reads pub priv) E ∧
      Maximal.Above (projects E) (inst Q) :=
  (accept_iff _ _ _ _ _ _ _ _ _ _ _ _ A all _).mp (List.mem_filter.mp m).2

theorem pool_complete (A : Alphabet rank) (all : ∀ i, i ∈ rows)
    {P} (ok : Admits U K order T mode D C pub priv P) (above : Maximal.Above P (inst Q)) :
    ∃ F ∈ pool U K order T mode D C pub priv rows a Q packing, projects F = P := by
  obtain ⟨B,E,rfl,s,v,r⟩ := ok
  obtain ⟨F,m,eq,e,l⟩ := covers U K order T mode a Q packing A s v above
  refine ⟨F,List.mem_filter.mpr ⟨m,?_⟩,eq⟩
  exact (accept_iff _ _ _ _ _ _ _ _ _ _ _ _ A all F).mpr
    ⟨⟨e,l,by rwa [eq]⟩,by rwa [eq]⟩

def represents {B : Type} [DecidableEq B] (E : Matrix rank n B) : Bool :=
  match Decision.unify E with
  | some μ => Maximal.covers a Q (Maximal.public μ) && Maximal.covers a (Maximal.public μ) Q
  | none => false

theorem represents_iff {B : Type} [DecidableEq B] (A : Alphabet rank)
    (E : Matrix rank n B) : represents a Q E = true ↔ projects E = inst Q := by
  rw [represents]
  split
  · rename_i μ h
    rw [Maximal.projects_mgu (Decision.unify_mgu h),Bool.and_eq_true,
      Maximal.covers_iff A,Maximal.covers_iff A]
    exact ⟨fun ⟨b,c⟩ => c.eq b,fun eq => by rw [eq]; exact ⟨.refl _,.refl _⟩⟩
  · rename_i h
    refine ⟨fun no => by contradiction,?_⟩
    intro eq
    have bad := (includes_iff a Q A E).mpr (by rw [eq]; exact .refl _)
    rw [includes,h] at bad
    contradiction

def present :=
  (pool U K order T mode D C pub priv rows a Q packing).find? (represents a Q)

theorem present_sound (A : Alphabet rank) (all : ∀ i, i ∈ rows) {F}
    (h : present U K order T mode D C pub priv rows a Q packing = some F) :
    projects F = inst Q ∧ LeadAnswer U K order T mode D C (reads pub priv) F :=
  ⟨(represents_iff a Q A F).mp (List.find?_some h),
    (pool_sound _ _ _ _ _ _ _ _ _ _ _ _ _ A all (List.mem_of_find?_eq_some h)).1⟩

theorem present_iff (A : Alphabet rank) (all : ∀ i, i ∈ rows) :
    (present U K order T mode D C pub priv rows a Q packing).isSome ↔
      Admits U K order T mode D C pub priv (inst Q) := by
  constructor
  · intro h
    obtain ⟨F,m⟩ := Option.isSome_iff_exists.mp h
    exact ⟨_,_,present_sound _ _ _ _ _ _ _ _ _ _ _ _ _ A all m⟩
  · intro ok
    obtain ⟨F,m,eq⟩ := pool_complete _ _ _ _ _ _ _ _ _ _ _ Q packing A all ok (.refl _)
    exact Option.isSome_iff_ne_none.mpr fun no =>
      List.find?_eq_none.mp no F m ((represents_iff a Q A F).mpr eq)

end JCA.Designated.Seed
