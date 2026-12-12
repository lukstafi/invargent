import JCA.Unary.GuardCircuit

namespace JCA.Unary.Guarded
open CNF
variable {A X B : Type}

theorem guard_size (W : Nat) (gs : GuardList A X B) :
    (gs.flatMap (guard W)).length =
      (20 * W + 2) * Words.guardSymbols gs + 2 * W * gs.length := by
  induction gs with
  | nil => simp [Words.guardSymbols]
  | cons g gs ih =>
    rw [List.flatMap_cons,List.length_append,guard,testIf_size,ih,List.length_cons,
      Nat.mul_succ (2 * W),
      show Words.guardSymbols (g :: gs) = (g.lhs.length + g.rhs.length) + Words.guardSymbols gs
        from List.sum_cons,Nat.mul_add (20 * W + 2) _ (Words.guardSymbols gs)]
    dsimp only
    omega

theorem plain_size (W : Nat) (es : System A X) :
    (es.flatMap (plain (B := B) W)).length =
      (20 * W + 2) * Words.Normalize.symbols es + 2 * W * es.length := by
  induction es with
  | nil => simp [Words.Normalize.symbols]
  | cons p es ih =>
    rw [List.flatMap_cons,List.length_append,plain,testIf_size,ih,List.length_cons,
      Nat.mul_succ (2 * W),
      show Words.Normalize.symbols (p :: es) =
          (p.1.length + p.2.length) + Words.Normalize.symbols es from List.sum_cons,
      Nat.mul_add (20 * W + 2) _ (Words.Normalize.symbols es)]
    omega

/-- L selector occurrences, C clauses, n word symbols, m equations. -/
def count (L C n m : Nat) := 4 * L + 2 * C + clauseCount n m

def cost (cs : Words.CNF B) (gs : GuardList A X B) (es : System A X) :=
  count cs.flatten.length cs.length (total gs es) (gs.length + es.length)

theorem build_size (cs : Words.CNF B) (gs : GuardList A X B) (es : System A X) :
    (build cs gs es).length = cost cs gs es := by
  simp only [build,List.length_append,clause_size,guard_size,plain_size,pin,List.length_cons,
    List.length_nil,cost,count,clauseCount,total]
  rw [Nat.mul_add (20 * _ + 2),Nat.mul_add (2 * width _)]
  omega

theorem count_mono {L C n m l c x r : Nat} (hl : L ≤ l) (hc : C ≤ c)
    (hn : n ≤ x) (hm : m ≤ r) : count L C n m ≤ count l c x r := by
  have hw : width n ≤ width x := by unfold width; omega
  have ha := Nat.mul_le_mul (show 20 * width n + 2 ≤ 20 * width x + 2 by omega) hn
  have hb := Nat.mul_le_mul (show 2 * width n ≤ 2 * width x by omega) hm
  unfold count clauseCount
  omega

theorem quadratic {L C n m t : Nat} (hl : L ≤ t) (hc : C ≤ t) (hn : n ≤ t) (hm : m ≤ t) :
    count L C n m ≤ 44 * t ^ 2 + 30 * t + 2 := by
  refine Nat.le_trans (count_mono hl hc hn hm) ?_
  simp only [count,clauseCount,width,Nat.pow_two,Nat.mul_add,Nat.mul_one,
    Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
  omega

end JCA.Unary.Guarded
