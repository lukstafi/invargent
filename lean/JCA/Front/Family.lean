import JCA.Front.Terms

namespace JCA.Front
open DAG Direct Monadic Words
variable {S I : Type} {rank : S → Nat} {n l : Nat}
    (mono : Mono rank) (U : Fin n → Prop) [DecidablePred U]
    (ts : List (Tip (Const rank) n)) (ht : ts.length ≤ l) (hn : n ≤ l)
    (is : List I) (D C : I → Constraint rank (Fin n))

structure Source (l : Nat) (is : List I) (D C : I → Constraint rank (Fin n)) : Prop where
  indices : is.length ≤ l
  written : input is D C ≤ l
  eqs : count is D C ≤ l

def Within (l : Nat) (es : Constraint rank (Fin n)) :=
  Colouring.written es ≤ l ∧ es.length ≤ l

theorem each (h : Source l is D C) {i} (m : i ∈ is) :
    Within l (D i) ∧ Within l (C i) := by
  obtain ⟨ix,w,e⟩ := h
  clear ix
  unfold Within
  induction is with
  | nil => contradiction
  | cons j is ih =>
    simp only [input,count,List.map_cons,List.sum_cons] at w e ih
    rcases List.mem_cons.mp m with rfl|m
    · omega
    · exact ih m (by omega) (by omega)

def wordCost (l : Nat) := scanCost l ((3*l + 6*l + 1) + (3*l + 6*l + 1))
def guardCost (l : Nat) := scanCost l (visits l (scanCost l 1))
def rowCost (l : Nat) := (l + 2*l + 1) + ((l + 2*l + 1) + graphCost l)
def clauseCost (l : Nat) := scanCost l (rowCost l) + (orderCost l + chooseCost l)

theorem Within.le {es : Constraint rank (Fin n)} (h : Within l es) :
    3 * Colouring.written es + 6 * es.length + 1 ≤ 3*l + 6*l + 1 :=
  Nat.succ_le_succ (Nat.add_le_add (Nat.mul_le_mul_left _ h.1) (Nat.mul_le_mul_left _ h.2))

@[inline] def plainRun (h : Source l is D C) :
    DAG.Run (plain U mono is D C) (wordCost l) :=
  Stream.finish (Stream.loop _ is h.indices fun i m =>
    let small := each is D C h m
    Stream.append (Stream.weaken (e := fun _ => 3*l + 6*l + 1) (equationsRun mono U i (D i)) small.1.le)
      (Stream.weaken (e := fun _ => 3*l + 6*l + 1) (equationsRun mono U i (C i)) small.2.le))

@[inline] def guardsRun (hi : is.length ≤ l) :
    DAG.Run (guards ts is) (guardCost l) :=
  Stream.finish (Stream.loop _ is hi fun i _ =>
    byName hn _ fun x => mapped (connection i x) ts ht)

variable [DecidableEq S]

@[inline] def rowRun (i : I) (a : Within l (D i)) (b : Within l (C i)) :
    Stream (topology ts i (arcs mono (D i)) (arcs mono (C i))) (rowCost l) :=
  Stream.use ((arcsRun mono (D i)).weaken (show _ ≤ l + 2*l + 1 by unfold Within at a; omega))
    (fun d => topology ts i d (arcs mono (C i))) fun d e =>
    Stream.use ((arcsRun mono (C i)).weaken (show _ ≤ l + 2*l + 1 by unfold Within at b; omega))
      (topology ts i d) fun c f =>
      graphRun ts ht hn i d c (by rw [e,arcs,List.length_map]; exact a.2)
        (by rw [f,arcs,List.length_map]; exact b.2)

@[inline] def clausesRun (h : Source l is D C) :
    DAG.Run (clauses U mono ts is D C) (clauseCost l) :=
  Stream.finish (Stream.append
    (Stream.append (choicesRun ts ht hn) (orderRun ts ht hn U))
    (Stream.loop _ is h.indices fun i m =>
      let small := each is D C h m
      rowRun mono ts ht hn D C i small.1 small.2))

end JCA.Front
