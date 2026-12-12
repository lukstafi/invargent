import JCA.Front.Graph

namespace JCA.Front
open DAG Direct Monadic Words
variable {S I : Type} {rank : S → Nat} {n : Nat}
    (mono : Mono rank) (U : Fin n → Prop) [DecidablePred U]

def flattenRun : (p : Pattern rank (Fin n)) →
    DAG.Run (flatten mono p) ((flatten mono p).word.length + 1)
  | .hole x => (DAG.Run.unit ⟨[],.inr x⟩).change (by rw [flatten])
  | .node f args =>
    if h : rank f = 0 then
      ⟨⟨[],.inl ⟨f,h⟩⟩,1,by rw [flatten,dif_pos h],by rw [flatten,dif_pos h]; exact Nat.le_refl _⟩
    else
      let j : Fin (rank f) := ⟨0,by omega⟩
      let r := flattenRun (args j)
      ⟨⟨⟨f,by have := mono f; omega⟩::r.result.word,r.result.leaf⟩,r.ticks+1,
        by rw [r.correct,flatten,dif_neg h],
        by rw [flatten,dif_neg h]; exact Nat.succ_le_succ r.bound⟩

def visit (p : Pattern rank (Fin n)) :
    DAG.Run (flatten mono p) (Colouring.size p) :=
  (flattenRun mono p).weaken (Nat.le_of_eq (written_length ..))

def arcsRun : (es : Constraint rank (Fin n)) →
    DAG.Run (arcs mono es) (Colouring.written es + 2 * es.length + 1)
  | [] => DAG.Run.unit []
  | e :: es =>
    let p := (visit mono e.lhs).both (visit mono e.rhs) fun a b => (vertex a.leaf,vertex b.leaf)
    (p.both (arcsRun es) List.cons).weaken (by
      simp only [List.length_cons,Colouring.written,List.map_cons,List.sum_cons]
      omega)

def wordRun (i : I) (p : Pattern rank (Fin n)) :
    DAG.Run (word U i (flatten mono p)) (3 * Colouring.size p + 2) :=
  ((visit mono p).bind (word U i) fun q e =>
    let l := Stream.weaken (e := fun _ => scanCost (Colouring.size p) 1)
      (Stream.map (Sum.inl (β := Unknown I n)) q.word)
      (scan_mono (show q.word.length ≤ Colouring.size p by
        rw [e,← written_length mono]; omega) (Nat.le_refl _))
    let ending : Stream (match q.leaf with
      | .inl _ => []
      | .inr x => if U x then [.inr (.localWord i x)] else
        [.inr (.shared x),.inr (.localWord i x)] : Expr (Letter rank) (Unknown I n)) 1 :=
      fun tail => ⟨_,1,rfl,Nat.le_refl _⟩
    Stream.finish (Stream.append l ending)).weaken
      (by unfold scanCost; omega)

def equationsRun (i : I) : (es : Constraint rank (Fin n)) →
    Stream (Direct.equations U mono i es) (3 * Colouring.written es + 6 * es.length + 1)
  | [] => Stream.nil
  | e :: es =>
    let pair := (wordRun mono U i e.lhs).both (wordRun mono U i e.rhs) Prod.mk
    Stream.weaken
      (Stream.append (Stream.use pair (fun x => [x]) (fun x _ => Stream.one x)) (equationsRun i es))
      (by simp only [List.length_cons,Colouring.written,List.map_cons,List.sum_cons]
          omega)

end JCA.Front
