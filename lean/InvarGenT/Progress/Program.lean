import InvarGenT.Progress.Install
import InvarGenT.Progress.Number

namespace InvarGenT.Progress
open Runtime Outcome Formula
variable {V : Type} {M : Machine V} {s : Scope} {inv : Invariant}
    {ext : External} {foreign : Name → V}

def Final (M : Machine V) (foreign : Name → V) (inv : Invariant) (ext : External)
    (Γ : Env) (ρ : Store V) (items : List Item) (δ : Store V) :=
  Loaded M.heap M.calls foreign ρ items δ ∧
    Models (Has inv ext M.heap) δ (items.foldl Item.extend Γ)

namespace Machine

theorem load_reports (mem : M.Storage s) (svc : M.Services .single inv ext)
    {ρ Γ items} (known : s.program items) (ok : WellTyped inv Γ items)
    (supplied : ∀ i ∈ items, Supplies inv ext M.heap foreign i)
    (env : Models (Has inv ext M.heap) ρ Γ) (d : Nat) :
    Reports (Final M foreign inv ext Γ ρ items) (Pending M.heap M.calls foreign d ρ items)
      (Uncovered M.heap M.calls foreign ρ items) (M.load foreign d ρ items) := by
  induction ok generalizing ρ with
  | nil => exact ⟨.nil,env⟩
  | @cons Γ i items initial _ ih =>
    rw [load]
    apply (install_reports mem svc (known _ (.head _)) initial env d items).bind
    intro δ installed
    have next := installed.1.models svc.accurate svc.contract (supplied _ (.head _)) initial env
    have tail := ih (fun j m => known j (.tail _ m))
      (fun j m => supplied j (.tail _ m)) next
    apply tail.map
    · exact fun _ h => ⟨.cons installed h.1,h.2⟩
    · exact fun ⟨_,_,focus,dep⟩ => ⟨_,_,.later installed.1 focus,dep⟩
    · exact .later installed.1

/-- Run definitions in order and evaluate every attached test.
    The conclusion distinguishes a final typed environment, a pending
    evaluation of the stated depth and a missing pattern or guard. -/
theorem checked_load {check : Prop → Formula → Prop} (trust : Reliable check)
    {facts : Nat → Invariant} {r : Nat} (mem : M.Storage s)
    (rounds : Rounds (Rule s.ctor) facts) (prims : Contract (facts r) ext M.heap M.calls)
    (available : ∀ x u a b, ext x a b → Has (facts r) ext M.heap u a → ∃ v, M.calls x u v)
    {ρ items Γ}
    (supplied : ∀ i ∈ items, Supplies (facts r) ext M.heap foreign i)
    (env : Models (Has (facts r) ext M.heap) ρ Γ)
    (ok : Checked check (facts r) Γ items)
    (known : s.program items) (d : Nat) :
    Reports (Final M foreign (facts r) ext Γ ρ items)
      (Pending M.heap M.calls foreign d ρ items)
      (Uncovered M.heap M.calls foreign ρ items) (M.load foreign d ρ items) :=
  load_reports mem ⟨accurate_round mem.known rounds r,prims,available⟩ known
    (checked_programs_are_typable trust ok) supplied env d

end Machine
end InvarGenT.Progress

namespace InvarGenT.Progress
open Runtime Formula Outcome Inventory

def noCalls : Name → Address → Option Address := fun _ _ => none
def noExternals : External := fun _ _ _ => False
def blank : Store Address := fun _ => Address.integer 0
def empty : Env := fun _ _ => False

def localItem : Item → Prop
  | .prim .. => False
  | _ => True

theorem narrow {small large : Ctor → Prop} (sub : ∀ k, small k → large k)
    {facts : Nat → Invariant} (ok : Rounds (Rule large) facts) :
    Rounds (Rule small) facts where
  initial := ok.initial
  step r t fields rule prev := by
    apply ok.step r t fields _ prev
    cases rule with
    | integer => exact .integer _
    | boolean => exact .boolean
    | arrow => exact .arrow ..
    | block a b known guard => exact .block a b (sub _ known) guard

theorem table_member {xs idx k} (declared : (table xs idx).scope.ctor k) :
    Entry.block k ∈ xs := by
  simp only [Table.scope,table] at declared
  split at declared
  · rename_i found
    cases declared
    exact List.mem_of_getElem? found
  · contradiction

/-- For a closed program no pre-existing heap assumptions are necessary.
    Use one numbering of the finite source inventory at all fuel levels. -/
theorem closed_program {check : Prop → Formula → Prop} (trust : Reliable check)
    {items : List Item} {declared : Ctor → Prop} {facts : Nat → Invariant} {r : Nat}
    (rounds : Rounds (Rule declared) facts)
    (includes : ∀ k, Entry.block k ∈ items.flatMap item → declared k)
    (locals : ∀ i ∈ items, localItem i) (shape : any.program items)
    (ok : Checked check (facts r) empty items) :
    ∃ t : Table, t.Closed ∧ ∀ d,
      let M := t.machine noCalls
      Reports (Final M blank (facts r) noExternals empty blank items)
        (Pending M.heap M.calls blank d blank items)
        (Uncovered M.heap M.calls blank blank items) (M.load blank d blank items) := by
  obtain ⟨idx,num⟩ := numbering (items.flatMap item)
  obtain ⟨cl,known⟩ := Inventory.program shape num
  refine ⟨_,cl,fun d => ?_⟩
  apply Machine.checked_load trust (Table.storage _ cl noCalls)
    (narrow (fun k h => includes k (table_member h)) rounds) _ _ _ _ ok known d
  · exact fun _ _ _ _ _ bad => False.elim bad
  · exact fun _ _ _ _ bad => False.elim bad
  · intro i m
    have hi := locals i m
    cases i with
    | prim => exact False.elim hi
    | _ => trivial
  · exact fun _ _ bad => False.elim bad

end InvarGenT.Progress
