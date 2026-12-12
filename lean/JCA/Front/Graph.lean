import JCA.Front.Table
import JCA.Direct.Size

namespace JCA.Front
open DAG Direct Monadic Words
variable {A B C I : Type} {l n : Nat}

@[inline] def mapped (f : A → B) (xs : List A) (h : xs.length ≤ l) :
    Stream (xs.map f) (scanCost l 1) :=
  Stream.weaken (Stream.map _ _) (scan_mono h (Nat.le_refl _))

@[inline] def givenNames (hn : n ≤ l) (f : Fin n → B) :
    Stream ((names n).map f) (visits l 1) :=
  Stream.use ((enumerate (fun i : Fin n => i)).weaken (Nat.succ_le_succ hn))
    (fun xs => xs.map f) (fun xs eq =>
      mapped _ xs (by rw [eq,List.length_ofFn]; exact hn))

def vertexCost (l : Nat) := visits l 1 + scanCost l 1
def arcCost (l : Nat) := visits l (scanCost l 1) + scanCost l 1
def limit (l : Nat) := l + l*l
def graphCost (l : Nat) :=
  arcCost l + (vertexCost l + (limit l + 1 +
    (scanCost l 2 + (scanCost l (scanCost l 2) + tabCost (l+l) (limit l)))))

variable (ts : List (Tip C n)) (ht : ts.length ≤ l) (hn : n ≤ l)

@[inline] def vertexRun : DAG.Run (vertices ts) (vertexCost l) :=
  Stream.finish (Stream.append (mapped _ _ ht) (givenNames hn _))

@[inline] def insertRun (d : Arcs C n) (hd : d.length ≤ l) :
    DAG.Run (Direct.insert (I := I) ts d) (arcCost l) :=
  Stream.finish (Stream.append (mapped _ _ hd)
    (byName hn _ fun _ => mapped _ ts ht))

theorem vertexLength : (vertices ts).length = ts.length + n := by simp [vertices,names]

theorem insertLength (d : Arcs C n) :
    (Direct.insert (I := I) ts d).length = d.length + n * ts.length := by
  rw [Direct.insert,List.length_append,List.length_map,
    flat_length _ _ (k := ts.length) (fun _ => List.length_map _)]
  simp [names]

variable [DecidableEq C]

def compatibleRun (f : Vertex C n → Vertex C n → Wire C I n) (a b) :
    Stream (compatible f a b) 2 := by
  cases a <;> cases b <;> simp only [compatible]
  · split
    · exact Stream.visit Stream.nil
    · exact Stream.visit (Stream.one _)
  all_goals exact Stream.visit Stream.nil

@[inline] def graphRun (i : I) (d c : Arcs C n) (hd : d.length ≤ l) (hc : c.length ≤ l) :
    Stream (topology ts i d c) (graphCost l) :=
  let R := Wire.path i
  let goals (k) := c.flatMap fun p => force (R k p.1 p.2) true
  let tests (k) := ts.flatMap fun a => ts.flatMap (compatible (R k) a)
  Stream.use (insertRun (I := I) ts ht hn d hd)
    (fun es => table (vertices ts) R es ++ tests es.length ++ goals es.length)
    fun es eq =>
      have le : es.length ≤ limit l := by
        rw [eq,insertLength]; exact Nat.add_le_add hd (Nat.mul_le_mul hn ht)
      Stream.use (vertexRun ts ht hn)
        (fun vs => table vs R es ++ tests es.length ++ goals es.length)
        fun vs e =>
          have lv : vs.length ≤ l+l := by rw [e,vertexLength]; exact Nat.add_le_add ht hn
          Stream.use ((sizeRun es).weaken (Nat.succ_le_succ le))
            (fun k => table vs R es ++ tests k ++ goals k) fun k h =>
              let r := Stream.weaken (e := fun _ => tabCost (l+l) (limit l))
                (countdown vs lv R es k h.symm)
                (Nat.add_le_add_right (scan_mono (show k ≤ limit l by omega) (Nat.le_refl _)) _)
              Stream.append (Stream.append r
                (Stream.loop _ ts ht fun a _ =>
                  Stream.loop _ ts ht fun b _ => compatibleRun (R k) a b))
                (Stream.loop (fun p => force (R k p.1 p.2) true) c hc fun _ _ =>
                  Stream.visit (Stream.one _))

end JCA.Front
