import JCA.LocalSlots.Portable

namespace JCA.LocalSlots.Packet
open Programs Pattern Branching

variable {S T X H B : Type} {r : S → Nat} {k : T → Nat}

variable (xs : Packet r) (i : Bool)

abbrev Key := Fin xs.length
abbrev Slot := Key xs × Nat
abbrev Name := Nat ⊕ Slot xs

def answer (j : Key xs) : Pattern (wire r) (Name xs) :=
  (xs.get j).2.sub (fun z => hole (.inl z))

def pre (j : Key xs) : Pattern (wire r) (Name xs) :=
  (before i (xs.get j)).sub (fun z => hole (.inr (j,z)))

def post (j : Key xs) : Pattern (wire r) (Slot xs) :=
  (after i (xs.get j)).sub (fun z => hole (j,z))

def joint : Constraint (wire r) (Name xs) :=
  List.ofFn fun j => ⟨answer xs j,pre xs i j⟩

theorem joint_iff (η : Name xs → Tree (wire r)) :
    Holds (joint xs i) η ↔ ∀ j, (xs.get j).2.eval (fun z => η (.inl z)) =
      (before i (xs.get j)).eval (fun z => η (.inr (j,z))) := by
  simp [Holds,joint,List.mem_ofFn,answer,pre,eval_sub,eval]

theorem extend (θ : Nat → Tree (wire r))
    (h : ∀ x ∈ xs, Matches (before i x) (x.2.eval θ)) :
    ∃ ρ, Holds (joint xs i) (Sum.elim θ ρ) := by
  have row j := h (xs.get j) (xs.get_mem j)
  exact ⟨fun y => (row y.1).choose y.2,(joint_iff ..).mpr fun j => (row j).choose_spec⟩

theorem uses {η : Name xs → Tree (wire r)} (sat : Holds (joint xs i) η) :
    ∀ x ∈ xs, Matches (before i x) (x.2.eval (fun z => η (.inl z))) := by
  intro x m
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp m
  exact ⟨_,(joint_iff ..).mp sat j⟩

def output (μ : Name xs → Pattern (wire r) (Name xs)) (j : Key xs) := (answer xs j).sub μ

variable [DecidableEq S]

/-- A profile stream carries its own positive certificate. Unify the
    scheme with the initial patterns, then check that the refined
    output is an instance of all the final patterns at once. -/
def checkRow :=
  match Decision.unify (joint xs i) with
  | none => false
  | some μ => Maximal.covers base (post xs i) (output xs μ)

def check := checkRow xs false && checkRow xs true

theorem checkRow_iff : checkRow xs i = true ↔ Pass xs i := by
  rw [checkRow]
  cases run : Decision.unify (joint xs i) with
  | none =>
    refine ⟨fun h => by contradiction,?_⟩
    rintro ⟨⟨θ,h⟩,_⟩
    obtain ⟨ρ,sat⟩ := extend xs i θ h
    have bad := (Decision.unify_iff base _).mpr ⟨_,sat⟩
    rw [run] at bad
    contradiction
  | some μ =>
    have m := Decision.unify_mgu run
    rw [Maximal.covers_iff (alphabet r)]
    constructor
    · intro h
      refine ⟨⟨_,uses xs i (m.unifies.instances (fun _ => base))⟩,?_⟩
      intro θ ok x mem
      obtain ⟨ρ,sat⟩ := extend xs i θ ok
      let η := Sum.elim θ ρ
      obtain ⟨δ,eq⟩ := h _ ⟨η,fun _ => rfl⟩
      obtain ⟨j,rfl⟩ := List.mem_iff_get.mp mem
      have e := eq j
      simp only [output,post,answer,eval_sub,m.ground sat,eval,η,Sum.elim_inl] at e
      exact ⟨_,e⟩
    · intro h g hit
      obtain ⟨η,e⟩ := hit
      have good := h.2 _ (uses xs i (m.unifies.instances η))
      have row j := good (xs.get j) (xs.get_mem j)
      refine ⟨fun y => (row y.1).choose y.2,?_⟩
      intro j
      rw [e,post,output,answer,eval_sub,eval_sub,eval_sub]
      exact (row j).choose_spec

theorem check_iff : check xs = true ↔ Valid xs := by
  simp only [check,Bool.and_eq_true,checkRow_iff,Valid,Bool.forall_bool]

end JCA.LocalSlots.Packet
