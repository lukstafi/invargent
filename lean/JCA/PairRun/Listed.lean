import JCA.PairRun.Measured
import JCA.LowerRun.Lookup

namespace JCA.PairRun.Listed
open Words (Signature Letter System Solvable)

variable {S A X : Type} {rank : S → Nat} {m : Nat} [DecidableEq A]
    (alphabet : List A)

theorem code_le (a : A) : alphabet.idxOf a ≤ alphabet.length := by
  induction alphabet with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    by_cases e : x = a
    · subst x; simp
    · simp [List.idxOf_cons,beq_false_of_ne e,ih]

theorem unique (all : ∀ a, a ∈ alphabet) {x y : A}
    (eq : alphabet.idxOf x = alphabet.idxOf y) : x = y := by
  have h := LowerRun.idx_read (all x)
  rw [eq,LowerRun.idx_read (all y)] at h
  exact (Option.some.inj h).symm

/-- Preserve the source alphabet as a list. Its elements need only
    support equality and may be unrelated to the target signature. -/
def read (name : X → A) (x : X) := LowerRun.Meter.seek (name x) alphabet

variable (name : X → A) (s : Signature rank) (b : Letter rank)

/-- Even the reference function passed down through the nested scans
    names the metered search. The unmetered index is used only in proofs. -/
def code (x : X) := (read alphabet name x).result

theorem code_eq : code alphabet name = alphabet.idxOf ∘ name :=
  funext fun x => (read alphabet name x).correct

def lookup (d : Nat) (h : alphabet.length = d) : Lookup (code alphabet name) d := fun a =>
  let r := read alphabet name a
  ⟨r.result,r.ticks,rfl,by rw [← h]; exact r.bound⟩

def run (es : System X (Fin m)) :
    DAG.Run (compile s b (alphabet.idxOf ∘ name) es)
      (budget (Direct.cells es + alphabet.length) + 2*alphabet.length + 1) :=
  let d := LowerRun.Meter.length alphabet
  let r := PairRun.run s b (code alphabet name) d.result
    (fun a => by rw [code_eq,d.correct]; exact code_le alphabet (name a))
    (lookup alphabet name d.result d.correct.symm) es
  ⟨r.result,r.ticks+d.ticks,by rw [r.correct,code_eq],by
    have h : r.ticks ≤ budget (Direct.cells es + alphabet.length) := Nat.le_trans r.bound
      (Nat.le_of_eq (congrArg (fun n => budget (Direct.cells es+n)) d.correct))
    have := d.bound
    omega⟩

theorem work (es : System X (Fin m)) :
    (run alphabet name s b es).ticks ≤ (budget 1 + 3) * (Direct.cells es + alphabet.length + 1)^3 := by
  have time := (run alphabet name s b es).bound
  let l := Direct.cells es + alphabet.length
  have h : l+1 ≤ (l+1)^3 := by
    simpa using Nat.pow_le_pow_right (Nat.succ_pos l) (by decide : 1 ≤ 3)
  have g := work_degree l
  rw [Nat.add_mul]
  unfold l at *
  omega

theorem reduction (inj : ∀ {x y}, name x = name y → x = y)
    (all : ∀ a, a ∈ alphabet) (ne : s.g ≠ b) (mono : Monadic.Mono rank)
    (es : System X (Fin m)) : (run alphabet name s b es).result.Yes ↔ Solvable es := by
  rw [(run alphabet name s b es).correct]
  exact PairRun.reduction s b _ ne (fun eq => inj (unique alphabet all eq)) mono es

end JCA.PairRun.Listed
