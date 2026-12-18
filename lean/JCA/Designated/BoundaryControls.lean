import JCA.Designated.Boundary
import JCA.Designated.TrackControls

namespace JCA.Designated.Tracks.Example
open JCA.Binary (Cover)
open Forbidden Branching
noncomputable section

def alphabet : Cover Bool := ⟨[false,true],letters⟩
def vars : Cover Empty := ⟨[],fun x => nomatch x⟩
def keys := markers (atom false) rules alphabet vars
def n := size (dim vars) (width keys)
def allPorts := T (dim vars) (width keys)
def missing := Forbidden.read (dim vars) (width keys)

variable {S : Type} {r : S → Nat} (P : Padding r)

def query (i j) := problem P (atom false) rules alphabet vars (term i) (term j)

def Direction (rigid : Bool) (K : Mask n) (mode : Rule) :=
  let priv := fun _ => False
  Instance P (query P false true) rigid K priv mode missing ∧
  ¬ Instance P (query P true false) rigid K priv mode missing

theorem direction (rigid : Bool) (K : Mask n) (mode : Rule)
    (subset : ∀ i, K i → allPorts i) : Direction P rigid K mode :=
  let iff := fun i j => stageB P (atom false) rules alphabet vars (term i) (term j)
    rigid K (fun _ => False) mode subset
  ⟨(iff _ _).mpr directed_control.1,fun h => directed_control.2 ((iff _ _).mp h)⟩

def binary : Padding Binary.rank := ⟨false,true,rfl,by decide⟩

/-- The reverse instance changes verdict with exactly one read, even
    with no designation at all. -/
theorem restored (rigid : Bool) :
    let K := fun _ : Fin n => False
    Direction binary rigid K .weak ∧
    Instance binary (query binary true false) rigid K K .weak (fun _ _ => True) :=
  ⟨direction _ _ _ _ (fun _ h => h.elim),open_read _ _ _ _ _ _ (fun _ h => h.elim)⟩

def ternaryRank : Option Bool → Nat
  | none => 3
  | some false => 0
  | some true => 1

def ternary : Padding ternaryRank := ⟨some false,none,rfl,by decide⟩

theorem full (rigid : Bool) :
    Direction binary rigid allPorts .both ∧ Direction ternary rigid allPorts .both :=
  ⟨direction _ _ _ _ (fun _ h => h),direction _ _ _ _ (fun _ h => h)⟩

def edgeKey : Marker (table (atom false) (system rules)) (Option Empty) :=
  ⟨⟨(true,3),(true,0),.change (atom false) (atom true)⟩,by
    exact ⟨by decide,List.mem_singleton.mpr rfl⟩⟩

theorem slot_control (goal : Option Empty → Shade → Value rank Empty) :
    right (edgeKey,true) = right (edgeKey,false) ∧
    left goal (edgeKey,true) ≠ left goal (edgeKey,false) := shared goal edgeKey

def decoder := codes (atom false) rules alphabet vars

theorem marker_control : Binary.decode decoder (Binary.mark decoder edgeKey) =
    Tree.node (.inl edgeKey) Fin.elim0 := by
  rw [Binary.decode,Binary.run_mark]; rfl

theorem foreign_control (c : Shade) :
    encodeRaw (table (atom false) (system rules)) (Raw.mark (B := Option Empty) c c .shade) =
      Tree.node (.inr .junk) Fin.elim0 := by
  rw [encodeRaw,dif_neg (fun h => h.1 rfl)]

/-- An atom is not an object. Boxing still retains one list entry. -/
theorem box_control : Binary.run decoder (Binary.boxes [Binary.a]) =
    .seq [Tree.node (.inr .junk) Fin.elim0] := by
  have room := decoder.room (.cell none)
  rw [Binary.run_boxes decoder [Binary.a] (show 1 ≤ decoder.limit from Nat.le_trans (by decide : 1 ≤ 3) room)]
  rfl

end
end JCA.Designated.Tracks.Example
