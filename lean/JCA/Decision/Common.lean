import JCA.Decision.Emit

namespace JCA.Decision
open Certificate

variable {S I : Type} {rank : S → Nat} {n : Nat} [DecidableEq S]
  (rows : List I) (D C : I → Constraint rank (Fin n))

/-- One joint consistency test. Relevance is tested separately on
    each row so that the other premises do not hide a counterexample. -/
def verifyJoint (B : Bodies rank n) : Bool :=
  (unify ((joined D rows).map (Eqn.map B))).isSome &&
    rows.all (fun i => verify (D i) (C i) B)

variable {U : Fin n → Prop} {B : Bodies rank n}

theorem verify_joint (all : ∀ i, i ∈ rows) (A : Alphabet rank) (scope : Strategy U B) :
    verifyJoint rows D C B = true ↔ ∃ η, Joint U D C B η := by
  rw [verifyJoint,Bool.and_eq_true,unify_iff A.base,List.all_eq_true]
  constructor
  · rintro ⟨⟨η,together⟩,each⟩
    refine ⟨η,scope,fun i => ⟨scope,(all_active all η).mp together i,?_⟩⟩
    exact ((check_correct A _ _).mp (each i (all i))).2
  · rintro ⟨η,ok⟩
    refine ⟨⟨η,(all_active all η).mpr (fun i => (ok.each i).active)⟩,?_⟩
    intro i _
    exact (check_correct A _ _).mpr ⟨⟨η,(ok.each i).active⟩,(ok.each i).relevance⟩

variable (U) [DecidablePred U] (letters : List S)

omit [DecidablePred U] in
theorem jointly_possible (A : Alphabet rank) (answer : Common U D C) :
    (unify (joined D rows ++ joined C rows)).isSome = true := by
  obtain ⟨_,_,_,⟨g,instanceOf,active⟩,relevance⟩ := answer
  apply (unify_iff A.base _).mpr
  refine ⟨g,?_⟩
  intro e m
  rcases List.mem_append.mp m with pre | post
  · obtain ⟨i,_,h⟩ := List.mem_flatMap.mp pre
    exact active i e h
  · obtain ⟨i,_,h⟩ := List.mem_flatMap.mp post
    exact relevance i g instanceOf (active i) e h

def common : Option (Nat × Bodies rank n) :=
  if (unify (joined D rows ++ joined C rows)).isSome then
    let W := written (joined D rows) (joined C rows)
    best U letters (verifyJoint rows D C) (jointDepth n W.nodes.length rows.length)
  else none

/-- The same depth search decides the common-witness variant, even for
    empty families. -/
theorem common_iff (all : ∀ i, i ∈ rows) (full : ∀ s, s ∈ letters) (A : Alphabet rank) :
    (common rows D C U letters).isSome = true ↔ Common U D C := by
  unfold common
  by_cases hit : (unify (joined D rows ++ joined C rows)).isSome
  case neg =>
    rw [if_neg hit]
    exact ⟨fun h => by contradiction,fun h => (hit (jointly_possible rows D C U A h)).elim⟩
  rw [if_pos hit,search_iff full,joint_iff _ _ _ A]
  constructor
  · rintro ⟨T,scope,ok,_⟩
    exact ⟨T,(verify_joint rows D C all A scope).mp ok⟩
  · rintro ⟨T,η,ok⟩
    obtain ⟨R,t,next,_,depth,_⟩ := joint_shorten A all (written _ _) ok
    exact ⟨R,next.scope,(verify_joint rows D C all A next.scope).mpr ⟨t,next⟩,
      fun j _ => (height_iff _).mp (within_eval (depth j))⟩

theorem common_answer (all : ∀ i, i ∈ rows) (full : ∀ s, s ∈ letters) (A : Alphabet rank)
    {d : Nat} (yes : common rows D C U letters = some (d,B)) :
    Valid U (emit U B) ∧ (∃ g, projects (emit U B) g ∧ ∀ i, Holds (D i) g) ∧
      ∀ i g, projects (emit U B) g → Holds (D i) g → Holds (C i) g := by
  unfold common at yes
  split at yes <;> try contradiction
  have w := (optimal full yes).2
  obtain ⟨η,ok⟩ := (verify_joint rows D C all A w.scope).mp w.yes
  rw [(emits_exact U w.scope).eq]
  refine ⟨emits_valid U w.scope,⟨play B η,⟨η,fun _ => rfl⟩,?_⟩,?_⟩
  · exact fun i => (holds_map ..).mp (ok.each i).active
  · rintro i _ ⟨g,eq⟩ h
    rw [funext eq] at h ⊢
    exact (holds_map ..).mp ((ok.each i).relevance g ((holds_map ..).mpr h))

theorem compatible_iff (all : ∀ i, i ∈ rows) (full : ∀ s, s ∈ letters) (A : Alphabet rank)
    (inputs : ∀ i, InputOnly U (D i)) (together : ∃ g, ∀ i, Holds (D i) g) :
    (common rows D C U letters).isSome = true ↔ HasPrefixAnswer U D C :=
  (common_iff rows D C U letters all full A).trans
    (compatible U D C A.base inputs together).symm

end JCA.Decision
