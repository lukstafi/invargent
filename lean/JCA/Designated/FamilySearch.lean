import JCA.Designated.FamilyBound

namespace JCA.Designated.Family
open Pattern Certificate

variable {S I : Type} {rank : S → Nat} {n : Nat} {D C : I → System rank n}
    {rows : List I}

theorem holds_joined (all : ∀ i, i ∈ rows) (v : Inputs rank n) :
    Holds (joined D rows) v ↔ ∀ i, Holds (D i) v := by
  constructor
  · exact fun h i e m => h e (List.mem_flatMap.mpr ⟨i,all i,m⟩)
  · intro h e m
    obtain ⟨i,_,m⟩ := List.mem_flatMap.mp m
    exact h i e m

theorem active_iff (all : ∀ i, i ∈ rows) (E : System rank n) :
    (∃ v, Holds (E ++ joined D rows) v) ↔ ∃ v, Holds E v ∧ ∀ i, Holds (D i) v := by
  constructor
  · rintro ⟨v,h⟩
    exact ⟨v,fun e m => h _ (List.mem_append_left _ m),
      (holds_joined all _).mp fun e m => h _ (List.mem_append_right _ m)⟩
  · rintro ⟨v,h,h'⟩
    exact ⟨v,fun e m => (List.mem_append.mp m).elim (h e) ((holds_joined all _).mpr h' e)⟩

theorem necessary {R : Relation rank (Fin n)} (all : ∀ i, i ∈ rows) (ok : Shared D C R) :
    ∃ v, Holds (joined C rows ++ joined D rows) v := by
  obtain ⟨⟨g,h,d⟩,r⟩ := ok
  exact (active_iff all _).mpr ⟨g,(holds_joined all _).mpr (fun i => r i g h (d i)),d⟩

variable (U K : Mask n) (order : Comparison n) (T : Mask n) (mode : Rule)
    (rows : List I) (D C : I → System rank n) (pub : Comparison n) (priv : Mask n)
    [DecidableEq S] [DecidablePred U] [DecidablePred K] [DecidablePred T]
    [DecidableRel order] [DecidableRel pub] [DecidablePred priv]
    (base : Tree rank) (packing : Packing rank)

def test (E : System rank n) :=
  escape U K order mode (embed E) &&
  (Decision.unify (E ++ joined D rows)).isSome &&
  Designated.ordinary rows D C (embed E) &&
  (find U T (reads pub priv) [] base (embed E)).isSome

theorem test_iff (A : Alphabet rank) (all : ∀ i, i ∈ rows) (E : System rank n) :
    test U K order T mode rows D C pub priv base E ↔ Good U K order T mode D C pub priv E := by
  simp only [test,Bool.and_eq_true,escape_iff U K order A,Decision.unify_iff base,active_iff all,
    ordinary_iff A rows all,embed_projects,find_iff U T (reads pub priv) [] base (embed E) A (fun x => nomatch x)]
  exact ⟨fun ⟨⟨⟨e,a⟩,r⟩,v⟩ => ⟨e,v,a,fun i => (r i).2⟩,
    fun ⟨e,v,r⟩ => ⟨⟨⟨e,r.1⟩,ordinary r⟩,v⟩⟩

/-- Try the combined conclusion, then search over a finite set of
    constructors extracted from the packing and the written systems. -/
def solve : Option (System rank n) :=
  let check := test U K order T mode rows D C pub priv base
  let W := Decision.written (joined D rows) (joined C rows)
  if (Decision.unify (joined C rows ++ joined D rows)).isSome then
    if check (joined C rows) then some (joined C rows)
    else search check (symbols packing W.nodes) (limit n W.nodes.length rows.length)
  else none

theorem sound (A : Alphabet rank) (all : ∀ i, i ∈ rows) {E}
    (ok : solve U K order T mode rows D C pub priv base packing = some E) :
    Good U K order T mode D C pub priv E := by
  apply (test_iff _ _ _ _ _ _ _ _ _ _ _ A all E).mp
  rw [solve] at ok
  split at ok
  · split at ok
    · cases ok
      assumption
    · exact search_sound _ _ ok
  · contradiction

theorem solve_iff (A : Alphabet rank) (all : ∀ i, i ∈ rows)
    (policy : PublicClosed U T pub ∨ ∀ i, InputOnly (retained U T) (D i)) :
    (solve U K order T mode rows D C pub priv base packing).isSome ↔
      Common U K order T mode D C pub priv := by
  constructor
  · intro h
    obtain ⟨E,eq⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨esc,v,a⟩ := sound _ _ _ _ _ _ _ _ _ _ _ _ A all eq
    exact ⟨Empty,embed E,esc,v,by rwa [embed_projects]⟩
  · intro h
    obtain ⟨E,b,ok⟩ := (small_iff all (Decision.written _ _) A packing policy).mp h
    rw [solve,if_pos ((Decision.unify_iff base _).mpr (necessary all ok.2.2))]
    split
    · rfl
    · exact hit_search _ b ((test_iff _ _ _ _ _ _ _ _ _ _ _ A all _).mpr ok)

theorem compatible_iff (A : Alphabet rank) (all : ∀ i, i ∈ rows)
    (inputs : ∀ i, InputOnly (retained U T) (D i)) (sat : ∃ v, ∀ i, Holds (D i) v) :
    (solve U K order T mode rows D C pub priv base packing).isSome ↔
      HasLead U K order T mode D C pub priv :=
  (solve_iff _ _ _ _ _ _ _ _ _ _ _ _ A all (.inr inputs)).trans (compatible A inputs sat).symm

theorem one_iff (A : Alphabet rank) (D C : System rank n)
    (policy : PublicClosed U T pub ∨ InputOnly (retained U T) D) :
    (solve U K order T mode [()] (fun _ => D) (fun _ => C) pub priv base packing).isSome ↔
      HasLead U K order T mode (fun _ : Unit => D) (fun _ => C) pub priv := by
  rw [solve_iff _ _ _ _ _ _ _ _ _ _ _ _ A (fun _ => .head _)
    (policy.imp id (fun h _ => h))]
  refine ⟨common_lead,?_⟩
  rintro ⟨B,E,s,v,a⟩
  obtain ⟨g,h,d⟩ := (a ()).1
  exact ⟨B,E,s,v,⟨g,h,fun _ => d⟩,fun i => (a i).2⟩

end JCA.Designated.Family
