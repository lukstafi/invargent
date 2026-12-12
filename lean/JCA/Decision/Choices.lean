import JCA.Decision.Plans

namespace JCA.Decision.Active
open Pattern Certificate

variable {S : Type} {rank : S → Nat} {n : Nat}
  {Y : Bodies rank n}

/-- A forced bare letter cannot be built when all earlier generators
    start with constructors. -/
def blocked (U : Fin n → Prop) [DecidablePred U] [DecidableEq S]
    (μ ν : Bodies rank n) (vars : List (Fin n)) (q : Fin n) :=
  (request U μ ν q).isSome &&
    vars.all fun i => match ν i with | .node .. => true | .hole _ => false

def Barrier (Y : Bodies rank n) (vars : List (Fin n)) (stop : Fin n → Bool) :=
  ∀ x, stop x → ¬ Construct vars (hole x) Y

theorem barrier {U : Fin n → Prop} [DecidablePred U] [DecidableEq S]
    {μ ν B : Bodies rank n} {D C : Constraint rank (Fin n)}
    (joint : MGU (D ++ C) ν) (f : Frame U D C μ Y B) (vars : List (Fin n)) :
    Barrier Y vars (blocked U μ ν vars) := by
  intro x stop ok
  obtain ⟨hit,roots⟩ := (Bool.and_eq_true ..).mp stop
  obtain ⟨y,h⟩ := Option.isSome_iff_exists.mp hit
  obtain ⟨p,uses,eq⟩ := ok
  rw [sub,requested joint f h] at eq
  cases p with
  | node => rw [sub] at eq; contradiction
  | hole i =>
    have starts := List.all_eq_true.mp roots i (uses i rfl)
    rw [sub,← joint.factors f.solves i] at eq
    cases e : ν i with
    | hole => rw [e] at starts; contradiction
    | node => rw [e,sub] at eq; contradiction

variable (stop : Fin n → Bool)

/-- Inside a generator each leaf is ground or a rigid letter. A ground
    leaf needs no equation. A rigid leaf must copy a whole generator. -/
def direct (stop : Fin n → Bool) (vars : List (Fin n)) : Term rank n → Tests rank n
  | .hole x => if stop x then [] else [[]] ++ copies vars (hole x)
  | .node g args => copies vars (node g args) ++ combinations (fun i => direct stop vars (args i))

theorem pure_record {x} (pure : Ground (Y x)) (vars : List (Fin n)) :
    Records Y [[]] (Construct vars (hole x)) :=
  empty_record fun _ smaller => makes_ground (smaller x pure)

theorem direct_record {vars : List (Fin n)} (bar : Barrier Y vars stop) {t : Term rank n} (a : Atomic Y t)
    (ok : Construct vars t Y) : Records Y (direct stop vars t) (Construct vars t) := by
  induction t with
  | hole x =>
    rw [direct,if_neg (fun h => bar x h ok)]
    rcases a x rfl with pure | ⟨y,bare⟩
    · exact (pure_record pure _).left
    · obtain ⟨p,uses,eq⟩ := ok
      cases p with
      | hole i => exact (copy_record (uses i rfl) eq).right
      | node => rw [sub,sub,bare] at eq; contradiction
  | node g args ih =>
    rw [direct]
    exact decompose (fun i => ih i (atomic_child a i)) ok

def alternatives (stop : Fin n → Bool) (pieces : List (Term rank n)) (vars : List (Fin n)) (x : Fin n) :
    Tests rank n :=
  pieces.flatMap fun s => (direct stop vars s).map (fun E => ⟨hole x,s⟩ :: E)

/-- At an output residual try grounding, an immediate copy, or one
    expansion to a subterm of an input template. There is no recursion
    into further expansions. -/
def plans (stop : Fin n → Bool) (pieces : List (Term rank n)) (vars : List (Fin n)) : Term rank n → Tests rank n
  | .hole x => if stop x then [] else direct stop vars (hole x) ++ alternatives stop pieces vars x
  | .node g args => copies vars (node g args) ++ combinations (fun i => plans stop pieces vars (args i))

def Originate (pieces : List (Term rank n)) (Y : Bodies rank n) (t : Term rank n) :=
  ∀ x, occurs x t → ¬ Ground (Y x) → ∃ s ∈ pieces, Atomic Y s ∧ s.sub Y = Y x

theorem plan_record {pool : List (Term rank n)} {vars : List (Fin n)} {t : Term rank n}
    (bar : Barrier Y vars stop) (source : Originate pool Y t) (ok : Construct vars t Y) :
    Records Y (plans stop pool vars t) (Construct vars t) := by
  induction t with
  | hole x =>
    have openSlot := show ¬ stop x from fun h => bar x h ok
    rw [plans,if_neg openSlot]
    by_cases ground : Ground (Y x)
    · rw [direct,if_neg openSlot]
      exact (pure_record ground _).left.left
    · obtain ⟨s,mem,a,eq⟩ := source x rfl ground
      have built : Construct vars s Y := by
        rw [Construct,eq]
        exact ok
      obtain ⟨E,test,valid,h⟩ := direct_record stop bar a built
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
def candidates [DecidableEq S] (μ ν : Bodies rank n) : Tests rank n :=
  combinations fun i =>
    if Middle U i then
      plans (blocked U μ ν (earlier U i)) (pieces U ν) (earlier U i) (ν i)
    else [[]]

variable {U}

theorem candidates_record [DecidableEq S] (base : Tree rank) (inside : InputOnly (Source U) D)
    (premise : MGU D μ) (joint : MGU (D ++ C) ν) (f : Frame U D C μ Y B)
    (small : ProtectedSlots U ν Y) :
    Records Y (candidates U μ ν)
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
    obtain ⟨E,m,ok,h⟩ := plan_record _ (barrier joint f _) src valid
    exact ⟨E,m,ok,fun Z smaller sat _ => h Z smaller sat⟩
  · rename_i absent
    exact empty_record (fun _ _ hit => (absent hit).elim)

end JCA.Decision.Active
