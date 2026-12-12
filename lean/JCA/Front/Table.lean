import JCA.Front.Choices
import JCA.Direct.Graph

namespace JCA.Front
open DAG Monadic Direct Words
variable {B V : Type} {d l : Nat} [DecidableEq V]
    (vs : List V) (hv : vs.length ≤ l) (R : Nat → V → V → B)

/-- Each table entry emits at most eight clauses and 29 literals. -/
def pairCost (l : Nat) := scanCost l (scanCost l 37)
def tabCost (l k : Nat) := scanCost k (pairCost l) + pairCost l

@[inline] def initial : Stream (table vs R []) (pairCost l) :=
  Stream.loop _ vs hv fun _ _ => Stream.loop _ vs hv fun _ _ =>
    Stream.weaken (Stream.visit (Stream.one _)) (by decide)

def layer (s : B) (a b : V) (k : Nat) :=
  vs.flatMap fun x => vs.flatMap fun y =>
    update s (R (k+1) x y) (R k x y) (R k x a) (R k y b) (R k x b) (R k y a)

@[inline] def layerRun (s : B) (a b : V) (k : Nat) :
    Stream (layer vs R s a b k) (pairCost l) :=
  Stream.loop _ vs hv fun x _ => Stream.loop _ vs hv fun y _ =>
    fun t => ⟨update s (R (k+1) x y) (R k x y) (R k x a) (R k y b) (R k x b) (R k y a)
        ++ t,37,rfl,Nat.le_refl _⟩

/-- Count down the stage number. No scan of a suffix is needed. -/
private def stages : (es : List (Edge B V)) → (m : Nat) → es.length = m →
    Stream (table vs R es) (tabCost vs.length m)
  | [], m, _ => Stream.weaken (initial vs (Nat.le_refl _) R) (Nat.le_add_left ..)
  | (s,a,b)::es, 0, h => False.elim (by simp at h)
  | (s,a,b)::es, m+1, h =>
    let eq := Nat.succ.inj (show es.length+1 = m+1 from h)
    let now := layerRun vs (Nat.le_refl _) R s a b m
    let rest := stages es m eq
    fun tail => (Stream.visit (Stream.append now rest) tail).change
      (by rw [table,eq,layer]) |>.weaken (by simp only [tabCost,scan_succ]; exact Nat.le_of_eq (by ac_rfl))

@[inline] def countdown (es : List (Edge B V)) (m : Nat) (h : es.length = m) :
    Stream (table vs R es) (tabCost l m) :=
  have pair : pairCost vs.length ≤ pairCost l :=
    scan_mono hv (scan_mono hv (Nat.le_refl _))
  Stream.weaken (stages vs R es m h) (Nat.add_le_add (scan_mono (Nat.le_refl _) pair) pair)

@[inline] def tableRun (es : List (Edge B V)) (he : es.length ≤ d) :
    Stream (table vs R es) (d+1 + tabCost l d) :=
  Stream.use ((sizeRun es).weaken (Nat.succ_le_succ he)) (fun _ => table vs R es)
    (fun m eq => Stream.weaken (countdown vs hv R es m eq.symm)
      (Nat.add_le_add_right (scan_mono (eq.symm ▸ he) (Nat.le_refl _)) _))

end JCA.Front
