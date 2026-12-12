import JCA.GroupRun.Mass
import JCA.Front.Terms

namespace JCA.GroupRun.Flat
open Monadic
variable {S : Type} {rank : S → Nat} {n : Nat} (mono : Mono rank)

abbrev Line (rank : S → Nat) (n : Nat) :=
  Monadic.Flat rank (Fin n) × Monadic.Flat rank (Fin n)

def line (e : Eqn rank (Fin n)) : Line rank n :=
  (flatten mono e.lhs,flatten mono e.rhs)

def equation (e : Line rank n) : Eqn rank (Fin n) :=
  ⟨rebuild e.1,rebuild e.2⟩

/-- Reverse the row while emitting it. The decoder reverses once to
    recover the original order of equations. -/
def page (es : Constraint rank (Fin n)) := (es.map (line mono)).reverse

def recover (xs : List (Line rank n)) := xs.reverse.map equation

theorem page_roundtrip (es : Constraint rank (Fin n)) : recover (page mono es) = es := by
  simp [recover,page,Function.comp_def,line,equation,tree_roundtrip]

/-- Both indices are suspended. The loop can emit each line without
    first evaluating a reference row or summing its sizes. -/
private def put (target : Unit → List (Line rank n)) (limit : Unit → Nat) :
    (es : Constraint rank (Fin n)) → (acc : List (Line rank n)) → (t : Nat) →
    page mono es ++ acc = target () → t + 8*mass es + 1 ≤ limit () →
    DAG.Work target (limit ())
  | [], acc, t, ok, le => ⟨acc,t+1,ok,le⟩
  | e::es, acc, t, ok, le =>
    let l := Front.visit mono e.lhs
    let r := Front.visit mono e.rhs
    put target limit es ((l.result,r.result)::acc)
      (t + 8*l.ticks + 8*r.ticks + 8)
      (by
        rw [l.correct,r.correct]
        simpa only [page,line,List.map_cons,List.reverse_cons,List.append_assoc,
          List.singleton_append] using ok)
      (by
        have := l.bound
        have := r.bound
        rw [mass_cons,fee] at le
        omega)

def pageRun (es : Constraint rank (Fin n)) :
    DAG.Run (page mono es) (8*mass es + 1) :=
  put mono (fun _ => page mono es) (fun _ => 8*mass es + 1) es [] 0
    (List.append_nil _) (by simp)

private theorem visit_ticks (p : Pattern rank (Fin n)) :
    (Front.visit mono p).ticks = Colouring.size p := by
  change (Front.flattenRun mono p).ticks = _
  rw [← written_length mono]
  induction p with
  | hole => rfl
  | node f args ih =>
    by_cases h : rank f = 0
    · simp only [Front.flattenRun,flatten,dif_pos h,List.length_nil]
    · simp only [Front.flattenRun,flatten,dif_neg h,List.length_cons,ih]

private theorem put_ticks (target : Unit → List (Line rank n)) (limit : Unit → Nat)
    (es : Constraint rank (Fin n)) (acc : List (Line rank n)) (t : Nat)
    (ok : page mono es ++ acc = target ()) (le : t + 8*mass es + 1 ≤ limit ()) :
    (put mono target limit es acc t ok le).ticks = t + 8*mass es + 1 := by
  induction es generalizing acc t with
  | nil => rfl
  | cons e es ih =>
    rw [put]
    simp only [ih,visit_ticks,mass_cons,fee]
    omega

theorem page_ticks (es : Constraint rank (Fin n)) :
    (pageRun mono es).ticks = 8*mass es + 1 := by
  rw [pageRun,put_ticks,Nat.zero_add]

end JCA.GroupRun.Flat
