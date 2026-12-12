import JCA.Decision.Plans

namespace JCA.Decision.Active
open Pattern Certificate

variable {S : Type} {rank : S → Nat} {n : Nat}
  {Y : Bodies rank n}

/-- Inside a generator each leaf is ground or a rigid letter. A ground
    leaf needs no equation. A rigid leaf must copy a whole generator. -/
def direct (vars : List (Fin n)) : Term rank n → Tests rank n
  | .hole x => [[]] ++ copies vars (hole x)
  | .node g args => copies vars (node g args) ++ combinations (fun i => direct vars (args i))

theorem pure_record {x} (pure : Ground (Y x)) (vars : List (Fin n)) :
    Records Y [[]] (Construct vars (hole x)) :=
  empty_record fun _ smaller => makes_ground (smaller x pure)

theorem direct_record {vars : List (Fin n)} {t : Term rank n} (a : Atomic Y t)
    (ok : Construct vars t Y) : Records Y (direct vars t) (Construct vars t) := by
  induction t with
  | hole x =>
    rw [direct]
    rcases a x rfl with pure | ⟨y,bare⟩
    · exact (pure_record pure _).left
    · obtain ⟨p,uses,eq⟩ := ok
      cases p with
      | hole i => exact (copy_record (uses i rfl) eq).right
      | node => rw [sub,sub,bare] at eq; contradiction
  | node g args ih =>
    rw [direct]
    exact decompose (fun i => ih i (atomic_child a i)) ok

def alternatives (pieces : List (Term rank n)) (vars : List (Fin n)) (x : Fin n) :
    Tests rank n :=
  pieces.flatMap fun s => (direct vars s).map (fun E => ⟨hole x,s⟩ :: E)

/-- At an output residual try grounding, an immediate copy, or one
    expansion to a subterm of an input template. There is no recursion
    into further expansions. -/
def plans (pieces : List (Term rank n)) (vars : List (Fin n)) : Term rank n → Tests rank n
  | .hole x => direct vars (hole x) ++ alternatives pieces vars x
  | .node g args => copies vars (node g args) ++ combinations (fun i => plans pieces vars (args i))

def Originate (pieces : List (Term rank n)) (Y : Bodies rank n) (t : Term rank n) :=
  ∀ x, occurs x t → ¬ Ground (Y x) → ∃ s ∈ pieces, Atomic Y s ∧ s.sub Y = Y x

theorem plan_record {pool : List (Term rank n)} {vars : List (Fin n)} {t : Term rank n}
    (source : Originate pool Y t) (ok : Construct vars t Y) :
    Records Y (plans pool vars t) (Construct vars t) := by
  induction t with
  | hole x =>
    rw [plans]
    by_cases ground : Ground (Y x)
    · rw [direct]
      exact (pure_record ground _).left.left
    · obtain ⟨s,mem,a,eq⟩ := source x rfl ground
      have built : Construct vars s Y := by
        rw [Construct,eq]
        exact ok
      obtain ⟨E,test,valid,h⟩ := direct_record a built
      apply Records.right
      refine ⟨⟨hole x,s⟩ :: E,List.mem_flatMap.mpr ⟨s,mem,List.mem_map.mpr ⟨E,test,rfl⟩⟩,?_,?_⟩
      · intro e m
        rcases List.mem_cons.mp m with rfl | rest
        · exact eq.symm
        · exact valid e rest
      · intro Z smaller sat
        have same : (hole x).sub Z = s.sub Z := sat _ (.head _)
        rw [Construct,same]
        exact h Z smaller (fun e m => sat _ (.tail _ m))
  | node g args ih =>
    rw [plans]
    exact decompose (fun i => ih i (fun x o => source x ⟨i,o⟩)) ok

variable (U : Fin n → Prop) [DecidablePred U]
  {D C : Constraint rank (Fin n)} {μ ν B : Bodies rank n}

def Middle (i : Fin n) := ¬ U i ∧ ¬ Datum U i ∧ ¬ Final U i
instance middleDecision (i : Fin n) : Decidable (Middle U i) := by
  unfold Middle Final
  infer_instance

/-- Only outputs between two inputs need guesses. -/
def candidates (ν : Bodies rank n) : Tests rank n :=
  combinations fun i =>
    if Middle U i then plans (pieces U ν) (earlier U i) (ν i) else [[]]

variable {U}

theorem candidates_record (base : Tree rank) (inside : InputOnly (Source U) D)
    (premise : MGU D μ) (joint : MGU (D ++ C) ν) (f : Frame U D C μ Y B)
    (small : ProtectedSlots U ν Y) :
    Records Y (candidates U ν)
      (fun Z => ∀ i, Middle U i → Construct (earlier U i) (ν i) Z) := by
  apply choices_record (P := fun i Z => Middle U i → Construct (earlier U i) (ν i) Z)
  intro i
  split
  · rename_i middle
    have src : Originate (pieces U ν) Y (ν i) := by
      intro x o mixed
      exact protected_origin base inside premise joint f mixed (small i x o mixed)
    have valid : Construct (earlier U i) (ν i) Y := by
      rw [Construct,joint.factors f.solves]
      exact ⟨B i,fun x o => (mem_earlier ..).mpr (f.scope.2 i middle.1 x o),f.produces i⟩
    obtain ⟨E,m,ok,h⟩ := plan_record src valid
    exact ⟨E,m,ok,fun Z smaller sat _ => h Z smaller sat⟩
  · rename_i absent
    exact empty_record (fun _ _ hit => (absent hit).elim)

end JCA.Decision.Active
