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

/-- Reverse a page into an accumulator. The writer takes neither a
    reference row nor a budget as a runtime argument. -/
private def put : Constraint rank (Fin n) → List (Line rank n) → Nat →
    List (Line rank n) × Nat
  | [], acc, t => (acc,t+1)
  | e::es, acc, t =>
    let l := Front.visit mono e.lhs
    let r := Front.visit mono e.rhs
    put es ((l.result,r.result)::acc) (t + 8*l.ticks + 8*r.ticks + 8)

private theorem put_spec (es : Constraint rank (Fin n)) (acc : List (Line rank n)) (t : Nat) :
    let out := put mono es acc t
    out.1 = page mono es ++ acc ∧ out.2 = t + 8*mass es + 1 := by
  induction es generalizing acc t with
  | nil => exact ⟨rfl,rfl⟩
  | cons e es ih =>
    simp only [put]
    obtain ⟨ok,time⟩ := ih (((Front.visit mono e.lhs).result,(Front.visit mono e.rhs).result)::acc)
      (t + 8*(Front.visit mono e.lhs).ticks + 8*(Front.visit mono e.rhs).ticks + 8)
    rw [ok,time]
    constructor
    · simp only [(Front.visit mono e.lhs).correct,(Front.visit mono e.rhs).correct,page,
        line,List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    · rw [visit_ticks,visit_ticks,mass_cons,fee]
      omega

def pageRun (es : Constraint rank (Fin n)) :
    DAG.Run (page mono es) (8*mass es + 1) :=
  let out := put mono es [] 0
  have h := put_spec mono es [] 0
  ⟨out.1,out.2,h.1.trans (List.append_nil _),Nat.le_of_eq (by simpa using h.2)⟩

theorem page_ticks (es : Constraint rank (Fin n)) :
    (pageRun mono es).ticks = 8*mass es + 1 := by
  simpa only [Nat.zero_add] using (put_spec mono es [] 0).2

end JCA.GroupRun.Flat
