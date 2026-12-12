import JCA.GuardRun.Lookup

namespace JCA.GuardRun
open Words Normalize DAG
variable {A X B : Type}

/-- Collect names directly into the tail. A letter is skipped and a
    variable contributes one list cell. -/
def prepend (tail : List X) :
    (e : Expr A X) → Run (vars e ++ tail) (2*e.length + 1)
  | [] => Run.unit tail
  | .inl _ :: e => (prepend tail e).visit.weaken
    (by rw [List.length_cons]; omega)
  | .inr x :: e => ((Run.unit x).both (prepend tail e) List.cons).weaken
    (by rw [List.length_cons]; omega)

def gatherCost (s e : Nat) := 2*s + 3*e + 1

def gather : (es : System A X) → Run (pool es) (gatherCost (symbols es) es.length)
  | [] => Run.unit []
  | (l,r)::es =>
    let right := (gather es).bind (fun t => vars r ++ t) (fun t _ => prepend t r)
    let both := right.bind (fun t => vars l ++ t) (fun t _ => prepend t l)
    both.visit.change (pool_cons l r es).symm |>.weaken (by
      rw [List.length_cons,show symbols ((l,r)::es) = l.length + r.length + symbols es from rfl]
      unfold gatherCost
      omega)

/-- The three arguments count structural name mass, symbols, and
    equations. The last summands charge for measuring the pool and
    packaging the output with its computed index bound. -/
def numberCost (w s e : Nat) :=
  gatherCost s e + (rate w * s + 4*e + 1 + (w+1) + 1)

theorem numberCost_mono {w s e w' s' e' : Nat} (hw : w ≤ w') (hs : s ≤ s') (he : e ≤ e') :
    numberCost w s e ≤ numberCost w' s' e' := by
  simp only [numberCost,gatherCost,rate]
  repeat' first | assumption | exact Nat.le_refl _ | apply Nat.add_le_add | apply Nat.mul_le_mul

variable [DecidableEq A] [DecidableEq X] [DecidableEq B]

def numbered (es : System A (GuardVar A X B)) : Output A := ⟨_,Words.number es⟩

private def placed (es : System A (GuardVar A X B)) (xs : List (GuardVar A X B)) : Output A :=
  ⟨xs.length,es.map fun e => (Number.expr xs e.1,Number.expr xs e.2)⟩

/-- One pass builds the pool for the entire system. The bound charges
    each symbol for a potential scan of that pool. -/
def numberRun (es : System A (GuardVar A X B)) :
    Run (numbered es) (numberCost (mass (pool es)) (symbols es) es.length) :=
  (gather es).bind (placed es) fun xs eq =>
    let n := xs.length
    let run := rename xs es
    ⟨⟨n,run.result⟩,run.ticks + (n+1) + 1,
      by rw [run.correct]; rfl,by
        have bound := run.bound
        have len := mass_length xs
        rw [← eq]
        exact Nat.add_le_add_right
          (Nat.add_le_add bound (Nat.add_le_add_right len _)) _⟩

end JCA.GuardRun
