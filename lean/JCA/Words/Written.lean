import JCA.Words.Counts
import JCA.Colouring.Size

namespace JCA.Words
open Pattern
variable {S X A : Type} {rank : S → Nat}

/-- Count one occurrence per connective, equation and term node. -/
def fee (s : Signature rank) (r : Row (Letter rank) X) : Nat :=
  let d := r.premise s
  let c := r.result s
  1 + d.length + c.length + Colouring.written d + Colouring.written c

def Gate.fee : Gate A X → Nat
  | .unit _ | .copy .. => 4
  | .letter .. => 5
  | .product .. => 7

variable (s : Signature rank)

theorem base_size : s.base.nodes = 1 := by
  rw [Signature.base,Tree.nodes]
  have empty (f : Fin (rank s.a) → Nat) : List.ofFn f = [] :=
    List.eq_nil_of_length_eq_zero (by simp [s.arity])
  rw [empty]
  rfl

private theorem one {k : Nat} (n : Nat) (h : k = 1) :
    (List.ofFn fun _ : Fin k => n).sum = n := by subst k; simp

private theorem sum_append (xs ys : List Nat) : (xs ++ ys).sum = xs.sum + ys.sum := by
  induction xs <;> simp_all [Nat.add_assoc]

theorem tip_size : s.tip.nodes = 2 := by
  rw [Signature.tip,next,Tree.nodes,one _ s.g.property,base_size]

theorem step_size (a : Letter rank) (t : Pattern rank X) :
    Colouring.size (step a t) = Colouring.size t + 1 := by
  rw [step,Colouring.size,one _ a.property]

theorem test_fee (g : Gate (Letter rank) X) : fee s (.test g) = g.fee := by
  cases g <;> simp [fee,Gate.fee,Row.premise,Row.result,Colouring.written,Colouring.size,step_size]

theorem split_fee (b : Bool) : fee s (Row.split (X := X) b) = 8 := by
  simp [fee,Row.premise,Row.result,Colouring.written,Colouring.size,tip_size,base_size]

theorem control_fee (x : X) : ((controls x).map (fee s)).sum = 31 := by
  simp [controls,fee,Row.premise,Row.result,Colouring.written,Colouring.size,base_size,step_size]

theorem controls_fee (xs : List X) : ((xs.flatMap controls).map (fee s)).sum = 31 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons,List.map_append,sum_append,control_fee,ih,List.length_cons]
    omega

/-- Count the coordinate list as written, retaining its duplicate
    entries just as the compiler retains the duplicate checks. -/
def written (b : Batch (Letter rank) X) :=
  (wires b.xs).length + (b.code.map (fee s)).sum

theorem written_batch (b : Batch (Letter rank) X) :
    written s b = 18 + 35 * b.xs.length + (b.gates.map Gate.fee).sum := by
  simp only [written,wire_count,Batch.code,rows,List.map_append,sum_append,
    List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,split_fee,controls_fee,
    List.map_map,Function.comp_def,test_fee]
  rw [show (fun x : Gate (Letter rank) X => x.fee) = Gate.fee from rfl]
  omega

theorem Gate.pack_fee (gs : List (Gate A X)) (g : {g // g ∈ gs}) :
    (Gate.pack gs g).fee = g.val.fee := by
  rcases g with ⟨g,h⟩
  cases g <;> rfl

theorem batch_fees (gs : List (Gate A X)) :
    ((Gate.batch gs).gates.map Gate.fee).sum = (gs.map Gate.fee).sum := by
  simp only [Gate.batch,List.map_map,Function.comp_def,Gate.pack_fee,List.attach_map_val]

namespace Normalize

theorem suffix_fees (i : Nat) (e : Expr A X) :
    ((suffix i e).map Gate.fee).sum =
      5 * (e.filter Sum.isLeft).length + 7 * (e.filter Sum.isRight).length + 4 := by
  induction e generalizing i with
  | nil => rfl
  | cons a e ih =>
    specialize ih (i+1)
    cases a <;> simp [suffix,Gate.fee,Sum.isLeft,Sum.isRight] at ih ⊢ <;> omega

theorem emit_fees (i : Nat) (es : System A X) :
    ((emit i es).map Gate.fee).sum = 5 * letters es + 7 * variables es + 12 * es.length := by
  induction es generalizing i with
  | nil => rfl
  | cons eq es ih =>
    obtain ⟨e,f⟩ := eq
    specialize ih (i+(e.length+1)+(f.length+1))
    simp only [letters,variables,emit,List.map_cons,List.sum_cons,Gate.fee,List.map_append,
      sum_append,suffix_fees,List.flatMap_cons,List.length_append,List.length_cons,
      List.filter_append] at ih ⊢
    omega

end Normalize

theorem written_eq (s : Signature rank) (es : System (Letter rank) X) :
    written s (compile es) = 18 + 75 * letters es + 112 * variables es + 152 * es.length := by
  rw [written_batch,compile,batch_fees,Normalize.emit_fees]
  simp only [Gate.batch,List.length_attach,Normalize.support_count]
  omega

theorem ThreeSAT.written_eq (s : Signature rank) (cs : Formula X) :
    written s (compile (encode s.g cs)) = 18 + 2028 * cs.length := by
  have counts := input_counts s.g cs
  rw [Words.written_eq]
  omega

end JCA.Words
