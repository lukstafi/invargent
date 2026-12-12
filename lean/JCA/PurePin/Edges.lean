import JCA.PurePin.Lift

namespace JCA.PurePin
open Pattern Partition LinearExamples
open GroundPin renaming Alphabet → Kit
variable {S H : Type} {rank : S → Nat}

variable {X : Type}

abbrev Edges (X : Type) := List (X × X)

def Equal {Y : Type} (E : Edges X) (f : X → Y) :=
  ∀ e ∈ E, f e.1 = f e.2

def terms (rank : S → Nat) (E : Edges X) : Constraint rank X :=
  E.map fun e => ⟨hole e.1,hole e.2⟩

theorem holds (E : Edges X) (v : X → Tree rank) :
    Holds (terms rank E) v ↔ Equal E v := by
  simp only [Holds,terms,List.forall_mem_map,eval,Equal]

theorem equal_map {Y : Type} (E : Edges X) (f : X → Y) (p : Y → Bool) :
    Equal (E.map (fun e => (f e.1,f e.2))) p ↔ Equal E (p ∘ f) := by
  simp only [Equal,List.forall_mem_map,Function.comp_apply]

variable (A : Kit rank) (D C : Edges X) (h : X → Nat)

def sample (x : X) : Pattern rank Empty := lift (A.spine (h x))

def Problem := Plain (terms rank D) (terms rank C) [sample A h]

def Answer (P : X → Pattern rank H) :=
  Ordinary (terms rank D) (terms rank C) (inst P) ∧ inst P (A.spine ∘ h)

theorem covers (T : Relation rank X) :
    LinearExamples.Covers [sample A h] T ↔ T (A.spine ∘ h) := by
  constructor
  · intro ex
    obtain ⟨v,ok,ρ,e⟩ := ex _ (.head _)
    have same : v = A.spine ∘ h := funext fun x => (e x).trans (eval_lift _ _)
    exact same ▸ ok
  · intro yes e m
    obtain rfl := List.mem_singleton.mp m
    exact ⟨_,yes,Empty.elim,fun _ => (eval_lift _ _).symm⟩

theorem read (yes : Problem A D C h) : ∃ (H : Type) (P : X → Pattern rank H),
    Answer A D C h P := by
  obtain ⟨H,E,row,ex⟩ := yes
  obtain ⟨v,sat,_⟩ := (row ()).1
  obtain ⟨P,e⟩ := presents_of_sat sat
  rw [e.eq] at row ex
  exact ⟨_,P,row,(covers A h _).mp ex⟩

theorem write {xs : List X} (all : ∀ x, x ∈ xs) {P : X → Pattern rank H}
    (a : Answer A D C h P) : Problem A D C h := by
  refine ⟨_,graph xs P,?_⟩
  rw [(graph_presents all P).eq]
  exact ⟨a.1,(covers A h _).mpr a.2⟩

/-- A cut of the translated heights that is constant on each premise
    edge must also be constant on the conclusion edges. -/
def Forces {Y : Type} (f : X → Y) :=
  ∀ p : Y → Bool, Equal D (p ∘ f) → Equal C (p ∘ f)

end JCA.PurePin
