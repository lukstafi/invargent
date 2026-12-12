import JCA.BitPins.OneBit
import JCA.BitPins.SpineSize
import JCA.BitPins.ZeroBased
import JCA.Partition.Controls

namespace JCA.BitPins.Controls
open Partition (Instance names)
open Partition.Controls (arity alpha yes no inputs_valid split_yes unsplit difference)
open LinearExamples

def marks (k : Nat) : Markers (arity k) := ⟨false,true,rfl,by decide⟩

theorem distinction (k : Nat) : target (marks k) yes ∧ ¬ target (marks k) no :=
  ⟨forward _ ⟨_,split_yes⟩,fun h => unsplit (reverse h)⟩

/-- A binary constructor lets the prefix-only instance pass. With
    independent pins, the unsplittable instance fails even there. -/
theorem branching : no.Target (arity 2) ∧ ¬target (marks 2) no :=
  ⟨(difference (alpha 2)).2.mpr ⟨true,by decide⟩,(distinction 2).2⟩

theorem five_fail (k : Nat) :
    ¬∃ V : Paint (arity k) no 5, Uses no V [(marks k).base,(marks k).pin true] ∧
      Forces (marks k) no V := by
  rw [bit_threshold,depth_iff]
  decide

/-- The same 32 coordinates need only five tests to recover the
    partition distinction, even though five cannot force freshness. -/
theorem five_distinguish (k : Nat) :
    Plain (yes.D (arity k)) (yes.C (arity k))
      (probes (marks k) yes (zeroBased (marks k) yes 5)) ∧
    ¬ Plain (no.D (arity k)) (no.C (arity k))
      (probes (marks k) no (zeroBased (marks k) no 5)) ∧
    ¬ Forces (marks k) no (zeroBased (marks k) no 5) :=
  ⟨(zero_reduction (marks k) yes 5 (by decide)).mpr ⟨_,split_yes⟩,
    fun h => unsplit ((zero_reduction (marks k) no 5 (by decide)).mp h),
    zero_not_fresh (marks k) no 5 (by decide)⟩

def first : no.Token := ⟨⟨0,by decide⟩,⟨0,by decide⟩⟩

theorem too_few (k : Nat) (i : Bit no) :
    Plain (no.D (arity k)) (no.C (arity k)) [complete (marks k) no,test (marks k) no i] ∧
    ¬target (marks k) no :=
  ⟨one_bit (marks k) first i,(distinction k).2⟩

theorem spine_distinction (k : Nat) (pos : 0 < k) :
    Plain (yes.D (arity k)) (yes.C (arity k)) (Spine.pair (marks k) yes) ∧
    ¬ Plain (no.D (arity k)) (no.C (arity k)) (Spine.pair (marks k) no) :=
  ⟨(Spine.reduction (marks k) yes pos).mpr ⟨_,split_yes⟩,
    fun h => unsplit ((Spine.reduction (marks k) no pos).mp h)⟩

def spineReport (k : Nat) (R : Instance) :=
  ((Spine.pair (marks k) R).length,volume (names R.width) (Spine.pair (marks k) R),
    Spine.size (marks k) R)

example : spineReport 1 yes = (2,664,914) := by decide +kernel
example : spineReport 2 no = (2,1192,1442) := by decide +kernel

def report (k : Nat) (R : Instance) :=
  (R.inputs.length,R.outputs.length,(R.D (arity k)).length,(R.C (arity k)).length,
    (samples (marks k) R).length,volume (names R.width) (samples (marks k) R),size (marks k) R)

/-- Read off roots, using none for an independent blank. -/
def column (x : no.Var) :=
  (samples (marks 2) no).map fun e => match e x with
    | .hole _ => none
    | .node a _ => some a

def trace := (column ⟨0,by decide⟩, column ⟨31,by decide⟩, column ⟨32,by decide⟩)

-- The library logarithm is opaque to kernel reduction. Determine
-- the bit count from the proved power bounds before running decide.
private def columns (k : Nat) (R : Instance) (d : Nat) : Samples (arity k) R.Var R.Var :=
  complete (marks k) R :: (names d).map fun i x =>
    if x.val < R.inputs.length then Pattern.lift ((marks k).pin ((x.val+1).testBit i.val))
    else Pattern.hole x

private theorem six (k : Nat) (R : Instance) (len : R.inputs.length = 32) :
    samples (marks k) R = columns k R 6 := by
  have hi : depth R.inputs.length ≤ 6 := (depth_iff ..).mpr (by rw [len]; decide)
  have lo : ¬depth R.inputs.length ≤ 5 :=
    mt (depth_iff ..).mp (by rw [len]; decide)
  exact congrArg (columns k R) (show depth R.inputs.length = 6 by omega)

example : trace =
    ([some false,some true,some false,some false,some false,some false,some false],
     [some false,some false,some false,some false,some false,some false,some true],
     [some false,none,none,none,none,none,none]) := by
  simp only [trace,column,six 2 no (by decide)]
  decide +kernel

example : report 0 yes = (32,36,30,30,7,476,731) := by
  simp only [report,size,six 0 yes (by decide)]
  decide +kernel
example : report 2 no = (32,36,30,30,7,638,893) := by
  simp only [report,size,six 2 no (by decide)]
  decide +kernel

end JCA.BitPins.Controls
