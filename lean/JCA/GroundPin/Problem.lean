import JCA.GroundPin.Labels

namespace JCA.GroundPin
open Pattern Partition LinearExamples
variable {S H : Type} {rank : S → Nat}

variable (A : Alphabet rank) (R : Instance)

inductive Port (R : Instance) where
  | marker : R.Step → Port R
  | anchor : R.Step → Port R
  | start : R.Item → Port R
  | unit : R.Token → Port R
deriving DecidableEq

open Port

def ports : List (Port R) :=
  R.steps.map marker ++ R.steps.map anchor ++ (names R.items).map start ++ R.tokens.map unit

theorem ports_all (x : Port R) : x ∈ ports R := by
  cases x <;> simp [ports,Instance.steps,Instance.tokens]

def D : Constraint rank (Port R) :=
  R.steps.map (fun s => ⟨hole (anchor s),lift (A.spine (target R s))⟩) ++
  R.tokens.map (fun t => ⟨hole (unit t),hole (start t.row)⟩)

def C : Constraint rank (Port R) :=
  R.steps.map (fun s => ⟨hole (marker s),lift A.base⟩)

/-- All anchors and starts equal the base in the example, so none of
    those coordinates can contain a high marker. -/
def high : Port R → Tree rank
  | marker s => A.spine (mark R s)
  | anchor _ | start _ => A.base
  | unit t => A.spine (signal R t)

def sample (x : Port R) : Pattern rank Empty := lift (high A R x)

def question := Plain (D A R) (C A R) [sample A R]

theorem premise (v : Port R → Tree rank) : Holds (D A R) v ↔
    (∀ s, v (anchor s) = A.spine (target R s)) ∧
    ∀ t : R.Token, v (unit t) = v (start t.row) := by
  simp [D,Holds,Instance.steps,Instance.tokens,eval,or_imp,forall_and]

theorem conclusion (v : Port R → Tree rank) : Holds (C A R) v ↔
    ∀ s : R.Step, v (marker s) = A.base := by
  simp [C,Holds,Instance.steps,eval]

theorem covers (T : Relation rank (Port R)) :
    LinearExamples.Covers [sample A R] T ↔ T (high A R) := by
  constructor
  · intro h
    obtain ⟨v,ok,ρ,e⟩ := h _ (.head _)
    simp only [sample,eval_lift] at e
    rwa [← funext e]
  · intro h e m
    obtain rfl := List.mem_singleton.mp m
    exact ⟨_,h,Empty.elim,fun _ => (eval_lift _ _).symm⟩

theorem patterns : question A R ↔
    ∃ (H : Type) (P : Port R → Pattern rank H),
      Ordinary (D A R) (C A R) (inst P) ∧ inst P (high A R) := by
  constructor
  · rintro ⟨H,E,row,ex⟩
    obtain ⟨v,sat,_⟩ := (row ()).1
    obtain ⟨P,h⟩ := presents_of_sat sat
    rw [h.eq] at row ex
    exact ⟨_,P,row,(covers A R _).mp ex⟩
  · rintro ⟨H,P,row,ex⟩
    refine ⟨_,graph (ports R) P,?_⟩
    rw [(graph_presents (ports_all R) P).eq]
    exact ⟨row,(covers A R _).mpr ex⟩

end JCA.GroundPin
