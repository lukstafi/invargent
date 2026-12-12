import JCA.Constants.Language

namespace JCA.Constants.Verifier
open DAG

variable {q n m t k l : Nat} {rank : Fin q → Nat}

/-- Charge for relabelling edges and enumerating addresses afresh at
    each implication. The plan and question are already parsed. -/
def singleCost (l : Nat) :=
  setupCost l l l l l + checkCost l l l l l 0

def singleRun (only : ∀ s, rank s = 0) (v : Mask n)
    (P : Problem rank n m) (B : Plan rank n k)
    (hn : n ≤ l) (hm : m ≤ l) (hk : k ≤ l)
    (hd : P.assumptions.length ≤ l) (hc : P.goals.length ≤ l) :
    DAG.Run (check v P B) (singleCost l) :=
  let a := checkRun (arity only) v P B
  let setup := setupCost n m k P.assumptions.length P.goals.length
  ⟨a.result,setup+a.ticks,a.correct,
    Nat.add_le_add (setup_mono hn hm hk hd hc)
      (Nat.le_trans a.bound (checkCost_mono hn hm hk hd hc (Nat.le_refl _)))⟩

def verifyCost (l : Nat) :=
  l + l + chainCost (scanCost l 3)
    (chainCost (singleCost l) (scanCost l (singleCost l)))

def verifyRun (only : ∀ s, rank s = 0) (u v : Mask n) (F : Family rank n m t)
    (B : Plan rank n k) (le : k ≤ n) (size : (Query.mk n m t u F).width ≤ l) :
    DAG.Run (verify u v F B) (verifyCost l) :=
  have dim : n + m + t + F.pooled.assumptions.length + F.pooled.goals.length ≤ l := size
  have hn : n ≤ l := by omega
  have hm : m ≤ l := by omega
  have ht : t ≤ l := by omega
  have hk := Nat.le_trans le hn
  let maskRun := (DAG.Run.all (p := fun i => !u.get i || v.get i)
    (fun i => (DAG.Run.unit (!u.get i)).disj (DAG.Run.unit (v.get i))) (Space.fin n).list).weaken
    (scan_mono (by simpa using hn) (Nat.le_refl _))
  let start := singleRun only v (blank F) B hn hm hk (Nat.zero_le _) (Nat.zero_le _)
  let row := fun i => singleRun only v (F.row i) B hn hm hk
    (Nat.le_trans (Family.row_length F.assumptions i)
      (show F.pooled.assumptions.length ≤ l by omega))
    (Nat.le_trans (Family.row_length F.goals i)
      (show F.pooled.goals.length ≤ l by omega))
  let each := (DAG.Run.all (p := fun i => check v (F.row i) B) row (Family.rows t)).weaken
    (scan_mono (by simpa [Family.rows] using ht) (Nat.le_refl _))
  let run := maskRun.conj (start.conj each)
  ⟨run.result,n+t+run.ticks,run.correct,Nat.add_le_add (Nat.add_le_add hn ht) run.bound⟩

def payloadCost (l : Nat) := witnessRate * (bits l l + 1) + 1 + verifyCost l

def payloadRun (only : ∀ s, rank s = 0) (I : Query rank) (w : Bits)
    (size : I.width ≤ l) (hq : q ≤ l) (len : w.length ≤ bits q I.n) :
    DAG.Run (bitCheck I.u I.F w) (payloadCost l) :=
  have hn : I.n ≤ l := by unfold Query.width at size; omega
  let parse := readWitness rank I.n w
  have lim := parse.limit (Nat.le_trans len (bits_mono hq hn))
  match e : parse.parsed with
  | some (W,[]) =>
    let run := verifyRun only I.u W.1 I.F W.2.2 (Nat.le_of_lt_succ W.2.1.isLt) size
    ⟨run.result,parse.ticks+1+run.ticks,
      by simp only [bitCheck,Codec.exactly,← parse.correct,e]; exact run.correct,
      Nat.add_le_add (Nat.add_le_add_right lim _) run.bound⟩
  | none | some (_, _::_) =>
    ⟨false,parse.ticks+1,by simp [bitCheck,Codec.exactly,← parse.correct,e],
      Nat.le_trans (Nat.add_le_add_right lim _) (Nat.le_add_right ..)⟩

end JCA.Constants.Verifier
