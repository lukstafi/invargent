import JCA.OffsetRun.SAT

namespace JCA.OffsetRun
open Words Monadic

def prefixWork := BitRun.total 1 + satWork * (Direct.satBound 1 + 1)^8
def prefixSpace := satSpace * (Direct.satBound 1 + 1)^8

theorem composition {k l : Nat} (h : k ≤ Direct.satBound 1 * (l+1)^5) (c : Nat) :
    c * (k+1)^8 ≤ c * (Direct.satBound 1 + 1)^8 * (l+1)^40 := by
  have pos := Nat.pow_pos (Nat.succ_pos l) (n := 5)
  have e : k+1 ≤ (Direct.satBound 1 + 1) * (l+1)^5 := by
    rw [Nat.succ_mul]
    exact Nat.add_le_add h pos
  rw [Nat.mul_assoc,show 40 = 5*8 from rfl,Nat.pow_mul,← Nat.mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left e _)

variable {S T I : Type} {rank : S → Nat} {target : T → Nat} {n : Nat}
    [DecidableEq S] [DecidableEq I] [Subsingleton (Letter rank)]
    (s : Signature target) (U : Fin n → Prop) [DecidablePred U] (mono : Mono rank)
    (alphabet : List S) (is : List I) (D C : I → Constraint rank (Fin n))

def prefixOutput := sat s (Direct.sat U mono alphabet is D C)

theorem prefix_size (symbols : List T) :
    (prefixOutput s U mono alphabet is D C).size symbols ≤ symbols.length +
      prefixSpace * (Direct.size alphabet is D C + 1)^40 :=
  Nat.le_trans (sat_size ..) (Nat.add_le_add_left
    (composition (Direct.sat_size U mono alphabet is D C) satSpace) _)

/-- State the composition at an arbitrary metered 3-CNF. Inlining
    prevents strict evaluation of the source-size proof index. -/
@[inline] def route {l : Nat} {cs : ThreeSAT.Formula Nat}
    (r : DAG.Run cs (BitRun.total l)) (size : cs.length ≤ Direct.satBound 1 * (l+1)^5) :
    DAG.Run (sat s cs) (prefixWork * (l+1)^40) :=
  let out := r.bind
    (n := satWork * (Direct.satBound 1 + 1)^8 * (l+1)^40)
    (sat s) fun ys eq => (satRun s ys).weaken (Nat.le_trans (sat_work _)
      (composition (by rw [eq]; exact size) _))
  out.weaken (by
    rw [prefixWork,Nat.add_mul]
    exact Nat.add_le_add_right (Nat.le_trans (BitRun.total_degree l)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos l) (by decide : 10 ≤ 40)))) _)

/-- The source may have no unary constructor. The target needs a
    constant and a unary constructor, possibly among other symbols. -/
def prefixRun : DAG.Run (prefixOutput s U mono alphabet is D C)
    (prefixWork * (Direct.size alphabet is D C + 1)^40) :=
  route s (BitRun.run U mono alphabet is D C) (Direct.sat_size ..)

def prefixExecute := BitRun.record (prefixRun s U mono alphabet is D C)

variable (A : Alphabet rank) (all : ∀ a, a ∈ alphabet) (cover : ∀ i, i ∈ is)
    (targetMono : Mono target)
include A all cover targetMono

theorem prefix_iff :
    (prefixOutput s U mono alphabet is D C).Yes ↔ HasPrefixAnswer U D C :=
  (sat_iff s targetMono _).trans (Direct.prefix_sat U mono alphabet is D C A all cover)

theorem prefix_reduction (symbols : List T) :
    let l := Direct.size alphabet is D C
    let out := prefixExecute s U mono alphabet is D C
    out.2 ≤ prefixWork * (l+1)^40 ∧
    out.1.size symbols ≤ symbols.length + prefixSpace * (l+1)^40 ∧
    (out.1.Yes ↔ HasPrefixAnswer U D C) := by
  intro l
  unfold prefixExecute
  exact BitRun.report (prefixRun s U mono alphabet is D C) (Nat.le_refl _)
    (fun p => p.size symbols ≤ symbols.length + prefixSpace * (l+1)^40 ∧
      (p.Yes ↔ HasPrefixAnswer U D C))
    ⟨prefix_size ..,prefix_iff s U mono alphabet is D C A all cover targetMono⟩

theorem plain_reduction (symbols : List T) :
    let l := Direct.size alphabet is D C
    let out := prefixExecute s (fun _ => False) mono alphabet is D C
    out.2 ≤ prefixWork * (l+1)^40 ∧
    out.1.size symbols ≤ symbols.length + prefixSpace * (l+1)^40 ∧
    (out.1.Yes ↔ HasAnswer D C) := by
  obtain ⟨w,z,h⟩ :=
    prefix_reduction s (fun _ => False) mono alphabet is D C A all cover targetMono symbols
  exact ⟨w,z,h.trans (Constants.plain_iff A D C).symm⟩

end JCA.OffsetRun
