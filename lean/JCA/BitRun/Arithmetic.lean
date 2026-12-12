import JCA.BitRun.Payload

namespace JCA.BitRun
open DAG Unary Unary.CNF Unary.Guarded Words.ThreeSAT
variable {A X B : Type}

theorem atom_small (z : A ⊕ X) (i n : Nat) : wireWeight (atomBit z i) ≤ n+1 := by
  cases z <;> exact Nat.succ_pos _

theorem sum_small {t : Expr A X} {n : Nat} (h : t.length ≤ n) (i : Nat) :
    wireWeight (sumBit t i) ≤ n+1 := by
  cases t with
  | nil => exact Nat.succ_pos _
  | cons => exact Nat.le_succ_of_le h

theorem emit_names (W : Nat) {w : Expr A X} {n : Nat} (h : w.length ≤ n) :
    Fits (fun x => wireWeight x ≤ n+1) (emitWord W w) := by
  induction w with
  | nil => simp [emitWord,Fits]
  | cons z t ih =>
    have small := Nat.le_of_succ_le h
    have wire := Nat.succ_le_succ small
    rw [emitWord,adder]
    refine fits_append (fits_append (fits_append (fits_pin wire) (fits_bits W ?_))
      (fits_pin wire)) (ih small)
    intro i
    exact fits_stage (atom_small _ _ _) (sum_small small _) wire wire wire wire wire wire

theorem plain_names (W : Nat) {es : System A X} {n : Nat} (h : Words.Normalize.symbols es ≤ n) :
    Fits (fun x => weight x ≤ n+1) (es.flatMap (plain (B := B) W)) := by
  induction es with
  | nil => simp [Fits]
  | cons p es ih =>
    change p.1.length + p.2.length + Words.Normalize.symbols es ≤ n at h
    have hl : p.1.length ≤ n := by omega
    have hr : p.2.length ≤ n := by omega
    rw [List.flatMap_cons,plain,testIf]
    refine fits_append (fits_append (fits_map _ (fits_append (emit_names W hl) (emit_names W hr)))
      (fits_bits W ?_)) (ih (by omega))
    exact fun i => fits_equal (Nat.succ_pos _) (sum_small hl i) (sum_small hr i)

theorem plain_payload (W : Nat) (es : System A X) :
    payload (es.flatMap (plain (B := B) W)) ≤
      (3 * (Words.Normalize.symbols es + 1)) *
      ((20 * W + 2) * Words.Normalize.symbols es + 2 * W * es.length) := by
  rw [← plain_size (B := B)]
  exact payload_le (plain_names _ (Nat.le_refl _))

theorem signal_size (w : Expr A X) (i : Nat) : wireWeight (Links.signal w i) ≤ 1 := by
  unfold Links.signal
  split <;> exact Nat.le_refl _

theorem link_payload (W : Nat) (gs : GuardList A X B) :
    payload (gs.flatMap (Links.test W)) ≤ 3 * (2 * W * gs.length) := by
  rw [← Links.tests_size]
  apply payload_le (q := 1)
  intro c m
  obtain ⟨g,_,k⟩ := List.mem_flatMap.mp m
  have fit : Fits (fun x => weight x ≤ 1) (Links.test W g) :=
    fits_bits W fun i =>
      fits_equal (Nat.le_refl _) (signal_size g.lhs i) (signal_size g.rhs i)
  exact fit c k

/-- A budget for the whole literal pool, including tags, word suffixes
    and selector suffixes. L counts the latter by input clause. -/
def volume (L G n e : Nat) :=
  6 + 12 * L + 3 * (n+1) * ((20 * width n + 2) * n + 2 * width n * e) +
    3 * (2 * width n * G)

theorem volume_mono {L G n e L' G' n' e' : Nat}
    (hl : L ≤ L') (hg : G ≤ G') (hn : n ≤ n') (he : e ≤ e') :
    volume L G n e ≤ volume L' G' n' e' := by
  unfold volume width
  repeat' first | assumption | exact Nat.le_refl _ | apply Nat.add_le_add | apply Nat.mul_le_mul

def size (cs : Words.CNF B) (gs : GuardList A X B) (es : System A X) :=
  volume (logic cs) gs.length (Words.Normalize.symbols es) es.length

theorem build_payload (cs : Words.CNF B) (gs : GuardList A X B) (es : System A X) :
    payload (Links.build cs gs es) ≤ size cs gs es := by
  have empty : payload ([] : Gates A X B) = 0 := rfl
  simp only [Links.build,Guarded.build,payload_append,Guarded.total,Words.guardSymbols,
    List.map_nil,List.sum_nil,List.flatMap_nil,empty,Nat.add_zero,Nat.zero_add,size,volume]
  rw [show payload (pin (Node.arith (A := A) (B := B) (X := X) (.fixed false)) false) = 3 from rfl,
    show payload (pin (Node.arith (A := A) (B := B) (X := X) (.fixed true)) true) = 3 from rfl]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.le_refl _) (logic_payload _))
    (plain_payload ..)) (link_payload ..)

end JCA.BitRun
