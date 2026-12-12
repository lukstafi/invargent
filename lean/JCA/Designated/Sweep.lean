import JCA.Designated.Extension

namespace JCA.Designated.Seed
open Pattern Certificate
open Maximal (Incomparable Public)

variable {S I : Type} {rank : S → Nat} {n : Nat}

abbrev Named (rank : S → Nat) (n : Nat) := Σ m, Matrix rank n (Fin m)

def view (F : Named rank n) := projects F.2

variable (U K : Mask n) (order : Comparison n) (T : Mask n) [DecidablePred T] (mode : Rule)
    (D C : I → System rank n) (pub : Comparison n) (priv : Mask n)
    [DecidableEq S] [DecidablePred U] [DecidablePred K] [DecidableRel order]
    [DecidableRel pub] [DecidablePred priv] (rows : List I) (a : Tree rank)
    (packing : Packing rank)

def atPoint (g : Inputs rank n) : List (Named rank n) :=
  (maximize U K order T mode D C pub priv rows a (Maximal.ground g) packing).map
    (fun E => ⟨_,E⟩)

theorem point_sound (A : Alphabet rank) (all : ∀ i, i ∈ rows) {g} {F}
    (mem : F ∈ atPoint U K order T mode D C pub priv rows a packing g) :
    LeadAnswer U K order T mode D C (reads pub priv) F.2 ∧
    IsMax U K order T mode D C pub priv (view F) ∧ view F g := by
  obtain ⟨E,m,rfl⟩ := List.mem_map.mp mem
  have b := maxima U K order T mode D C pub priv rows a (Maximal.ground g) packing A all
  exact ⟨(b.sound E m).1,b.maximal m,(Maximal.ground_iff a ..).mp (b.sound E m).2⟩

theorem point_iff (A : Alphabet rank) (all : ∀ i, i ∈ rows) (g) (P : Public rank n) :
    (∃ F ∈ atPoint U K order T mode D C pub priv rows a packing g, view F = P) ↔
      IsMax U K order T mode D C pub priv P ∧ P g := by
  rw [← Maximal.ground_iff a P g,← all_maxima _ _ _ _ _ _ _ _ _ _ a _ packing A all]
  simp only [atPoint,List.mem_map]
  exact ⟨fun ⟨_,⟨E,m,rfl⟩,e⟩ => ⟨E,m,e⟩,fun ⟨E,m,e⟩ => ⟨_,⟨E,m,rfl⟩,e⟩⟩

variable (batch : Nat → List (Inputs rank n))

def prior (k : Nat) := (List.range k).flatMap batch

def First (P : Public rank n) (k : Nat) :=
  (∃ g ∈ batch k, P g) ∧ ∀ j, j < k → ∀ g ∈ batch j, ¬ P g

def fresh (k : Nat) (F : Named rank n) :=
  !(prior batch k).any (fun g => includes a (Maximal.ground g) F.2)

theorem fresh_iff (A : Alphabet rank) (k : Nat) (F : Named rank n) :
    fresh a batch k F ↔ ∀ j, j < k → ∀ g ∈ batch j, ¬ view F g := by
  rw [fresh,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,List.any_eq_true]
  simp only [includes_iff a _ A,
    Maximal.ground_iff a,prior,List.mem_flatMap,List.mem_range,view]
  exact ⟨fun h j m g hit s => h ⟨g,⟨j,m,hit⟩,s⟩,fun h ⟨g,⟨j,m,hit⟩,s⟩ => h j m g hit s⟩

def proposals (k : Nat) :=
  ((batch k).flatMap (atPoint U K order T mode D C pub priv rows a packing)).filter
    (fresh a batch k)

def extendsNamed (F G : Named rank n) := (Maximal.witnesses a F.2 G.2).isSome

theorem extends_iff (A : Alphabet rank) (F G : Named rank n) :
    extendsNamed a F G ↔ Maximal.Above (view F) (view G) :=
  Maximal.witnesses_correct A a F.2 G.2

/-- Inspect any finite batch of ground examples. Emit the global
    maximal answers that cover a point of this batch and none in
    earlier batches. Suppress duplicates within the batch. -/
def sweep (k : Nat) :=
  Maximal.frontier (extendsNamed a) (proposals U K order T mode D C pub priv rows a packing batch k)

variable (A : Alphabet rank) (all : ∀ i, i ∈ rows) {k : Nat}

include A all in
theorem proposal_sound {F}
    (mem : F ∈ proposals U K order T mode D C pub priv rows a packing batch k) :
    LeadAnswer U K order T mode D C (reads pub priv) F.2 ∧
    IsMax U K order T mode D C pub priv (view F) ∧ First batch (view F) k := by
  obtain ⟨m,h⟩ := List.mem_filter.mp mem
  obtain ⟨g,hit,m⟩ := List.mem_flatMap.mp m
  obtain ⟨s,v,gF⟩ := point_sound _ _ _ _ _ _ _ _ _ _ _ _ A all m
  exact ⟨s,v,⟨g,hit,gF⟩,(fresh_iff _ _ A k F).mp h⟩

include A all in
theorem sweep_sound {F}
    (mem : F ∈ sweep U K order T mode D C pub priv rows a packing batch k) :
    LeadAnswer U K order T mode D C (reads pub priv) F.2 ∧
    IsMax U K order T mode D C pub priv (view F) ∧ First batch (view F) k := by
  have front := Maximal.frontier_spec _ (extends_iff a A)
    (proposals U K order T mode D C pub priv rows a packing batch k)
  exact proposal_sound _ _ _ _ _ _ _ _ _ _ _ _ _ A all (front.from_pool _ mem)

include A all in
theorem sweep_iff (P : Public rank n) :
    (∃ F ∈ sweep U K order T mode D C pub priv rows a packing batch k, view F = P) ↔
      IsMax U K order T mode D C pub priv P ∧ First batch P k := by
  refine ⟨fun ⟨F,m,e⟩ => e ▸ (sweep_sound _ _ _ _ _ _ _ _ _ _ _ _ _ A all m).2,?_⟩
  rintro ⟨ok,⟨g,hit,yes⟩,early⟩
  obtain ⟨F,m,rfl⟩ := (point_iff _ _ _ _ _ _ _ _ _ _ a packing A all g P).mpr ⟨ok,yes⟩
  have front := Maximal.frontier_spec _ (extends_iff a A)
    (proposals U K order T mode D C pub priv rows a packing batch k)
  obtain ⟨G,h,above⟩ := front.dominates F (List.mem_filter.mpr
    ⟨List.mem_flatMap.mpr ⟨g,hit,m⟩,(fresh_iff _ _ A k F).mpr early⟩)
  exact ⟨G,h,above.eq (ok.2 _ (sweep_sound _ _ _ _ _ _ _ _ _ _ _ _ _ A all h).2.1.1 above)⟩

end JCA.Designated.Seed
