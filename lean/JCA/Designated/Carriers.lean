import JCA.Designated.Layout

namespace JCA.Designated.Clauses.Layout
open Pattern Certificate

variable {m q n : Nat} {S : Type} {rank : S → Nat}
  (L : Layout m q n) (F : Formula m q)

def U : Mask n := fun i => ∃ b, L.input b = i
def T : Mask n := fun i => ∃ r, L.ask r = i
def read : Comparison n := fun i j =>
  ∃ r l, L.ask r = i ∧ access F r l ∧ L.carrier l = j

instance univDec : DecidablePred L.U := fun i => by unfold U; infer_instance

instance substDec : DecidablePred L.T := fun i =>
  decidable_of_iff (∃ r ∈ queries m q, L.ask r = i) (by simp [T])

instance readDec : DecidableRel (L.read F) := fun i j => by
  letI : ∀ r l, Decidable (access F r l) := by
    intro r l
    cases r <;> rw [access] <;> infer_instance
  exact decidable_of_iff (∃ r ∈ queries m q, ∃ l ∈ literals m,
    L.ask r = i ∧ access F r l ∧ L.carrier l = j) (by simp [read])

def eq (rank : S → Nat) (r : Query m q) : Eqn rank (Fin n) :=
  ⟨hole (L.ask r),hole (L.input (target r))⟩

def matrix (rank : S → Nat) : System rank n := (queries m q).map (L.eq rank)

theorem src (b) : L.U (L.input b) := ⟨b,rfl⟩

theorem moved (r) : L.T (L.ask r) := ⟨r,rfl⟩

theorem kept (b) : ¬ L.T (L.input b) := by
  rintro ⟨r,e⟩
  exact L.outside b r e.symm

theorem not_input (r) : ¬ L.U (L.ask r) := by
  rintro ⟨b,e⟩
  exact L.outside b r e

theorem observes (r : Query m q) (j : Fin n) :
    L.read F (L.ask r) j ↔ ∃ l, access F r l ∧ L.carrier l = j := by
  constructor
  · rintro ⟨r',l,e,h,i⟩
    cases L.unique e
    exact ⟨l,h,i⟩
  · exact fun ⟨l,h,i⟩ => ⟨r,l,rfl,h,i⟩

theorem source_neq (b) (l) : L.input b ≠ L.carrier l := by
  have := L.sees b l
  omega

variable (priv : Mask n)

/-- A witness constructing a bare input must itself be a single
    permitted name. No ground or compound term can supply that input. -/
theorem necessary (A : Alphabet rank)
    (valid : Leading L.U L.T (reads (L.read F) priv) (embed (L.matrix rank))) :
    Satisfiable F := by
  obtain ⟨σ,allowed,wins⟩ := (by_substitution ..).mp valid
  obtain ⟨G,scope,h⟩ := (Information.generic A).mp wins
  have unifies := (unifies_map ..).mp h
  apply extract F (fun b => (hole (L.input b) : Term rank n))
    (fun e => L.distinct (hole.inj e)) (fun l => G (L.carrier l))
  intro r
  have eq : (σ (L.ask r)).sub G = (σ (L.input (target r))).sub G :=
    unifies _ (List.mem_map.mpr ⟨r,mem_queries r,rfl⟩)
  rw [allowed.1 _ (L.kept _),sub,scope.1 _ (L.src _)] at eq
  cases e : σ (L.ask r) with
  | node g args => rw [e,sub] at eq; contradiction
  | hole j =>
    have read := allowed.2 _ (L.moved r) j (by rw [e]; rfl)
    obtain ⟨l,a,rfl⟩ := (L.observes F _ _).mp read
    rw [e,sub] at eq
    exact ⟨l,a,eq⟩

theorem sufficient (base : Tree rank) (sat : Satisfiable F) :
    Leading L.U L.T (reads (L.read F) priv) (embed (L.matrix rank)) := by
  classical
  obtain ⟨truth,pick,h⟩ := select sat
  let σ : Bodies rank n := fun i =>
    if t : L.T i then hole (L.carrier (pick t.choose)) else hole i
  let G : Bodies rank n := fun i =>
    if e : ∃ l, L.carrier l = i then hole (L.input (truth e.choose))
    else if L.U i then hole i else lift base
  have src (b) : G (L.input b) = hole (L.input b) := by
    have no : ¬ ∃ l, L.carrier l = L.input b := fun ⟨l,e⟩ => L.source_neq b l e.symm
    simp only [G,dif_neg no,if_pos (L.src b)]
  have car (l) : G (L.carrier l) = hole (L.input (truth l)) := by
    have hit : ∃ j, L.carrier j = L.carrier l := ⟨l,rfl⟩
    simp only [G,dif_pos hit,L.separate hit.choose_spec]
  have ask (r) : σ (L.ask r) = hole (L.carrier (pick r)) := by
    simp only [σ,dif_pos (L.moved r),L.unique (L.moved r).choose_spec]
  apply (by_substitution ..).mpr
  refine ⟨σ,⟨fun i hi => dif_neg hi,?_⟩,Information.realize (G := G) ⟨?_,?_⟩
    ((unifies_map ..).mpr ?_)⟩
  · rintro _ ⟨r,rfl⟩ j occ
    rw [ask] at occ
    exact (L.observes F r j).mpr ⟨pick r,(h r).1,Eq.symm occ⟩
  · rintro _ ⟨b,rfl⟩
    exact src b
  · intro i hi j occ
    unfold G at occ
    split at occ
    · rename_i hit
      cases (show j = L.input (truth hit.choose) from occ)
      exact ⟨L.src _,show L.input (truth hit.choose) < i from
        Nat.lt_of_lt_of_eq (L.sees _ hit.choose) (congrArg Fin.val hit.choose_spec)⟩
    · rw [if_neg (show ¬ L.U i from hi)] at occ
      exact (no_lift _ _ occ).elim
  · intro e m
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp m
    change (σ (L.ask r)).sub G = (σ (L.input (target r))).sub G
    rw [ask,sub,car,(h r).2,show σ (L.input (target r)) = hole (L.input (target r)) from
      dif_neg (L.kept _),sub,src]

theorem validity_iff (A : Alphabet rank) :
    Leading L.U L.T (reads (L.read F) priv) (embed (L.matrix rank)) ↔ Satisfiable F :=
  ⟨L.necessary F priv A,L.sufficient F priv A.base⟩

end JCA.Designated.Clauses.Layout
