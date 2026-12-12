import JCA.Front.Family
import JCA.Polynomial

namespace JCA.Front
open DAG Direct Words Monadic
variable {A B S I : Type} {rank : S → Nat} {n : Nat}

/-- One application of a fixed, constant-cost filter to each entry. -/
def select (f : A → Option B) : (xs : List A) →
    Stream (xs.filterMap f) (scanCost xs.length 1)
  | [], tail => DAG.Run.unit tail
  | x::xs, tail =>
      let t := select f xs tail
      ⟨match f x with
        | some y => y :: t.result
        | none => t.result,t.ticks+2,by
          rw [t.correct,List.filterMap_cons]
          cases f x <;> rfl,by
          rw [List.length_cons,scan_succ,Nat.add_comm 1]
          exact Nat.add_le_add_right t.bound 2⟩

termination_by structural xs _ => xs

@[inline] def leavesRun (rank : S → Nat) (alphabet : List S) (n : Nat) {l : Nat}
    (ha : alphabet.length ≤ l) (hn : n ≤ l) :
    DAG.Run (leaves rank alphabet n) (vertexCost l) :=
  Stream.finish (Stream.append
    (Stream.weaken (e := fun _ => scanCost l 1) (select _ alphabet) (scan_mono ha (Nat.le_refl _))) (givenNames hn _))

structure Prepared (rank : S → Nat) (I : Type) (n : Nat) where
  logic : CNF (Direct.Wire (Const rank) I n)
  links : List (Guard (Letter rank) (Unknown I n) (Direct.Wire (Const rank) I n))
  words : System (Letter rank) (Unknown I n)

variable [DecidableEq S] (U : Fin n → Prop) [DecidablePred U] (mono : Mono rank)
    (alphabet : List S) (is : List I) (D C : I → Constraint rank (Fin n))

def prepare : Prepared rank I n :=
  let ts := leaves rank alphabet n
  ⟨clauses U mono ts is D C,guards ts is,plain U mono is D C⟩

def budget (l : Nat) :=
  vertexCost l + (clauseCost l + (guardCost l + wordCost l + 1) + 1)

@[nospecialize] def prepareRun :
    DAG.Run (prepare U mono alphabet is D C) (budget (Direct.size alphabet is D C)) :=
  let l := Direct.size alphabet is D C
  have hn : n ≤ l := by unfold l Direct.size; omega
  have ha : alphabet.length ≤ l := by unfold l Direct.size; omega
  have small : Source l is D C := by constructor <;> unfold l Direct.size <;> omega
  (leavesRun rank alphabet n ha hn).bind
    (fun ts => Prepared.mk (clauses U mono ts is D C) (guards ts is) (plain U mono is D C))
    fun ts eq =>
      have ht : ts.length ≤ l := by
        rw [eq,leaves,List.length_append,List.length_map,names,List.length_ofFn]
        exact Nat.le_trans (Nat.add_le_add_right (List.length_filterMap_le ..) _)
          (show alphabet.length + n ≤ l by unfold l Direct.size; omega)
      (clausesRun mono U ts ht hn is D C small).both
        ((guardsRun ts ht hn is small.indices).both (plainRun mono U is D C small) Prod.mk)
        (fun cs r => Prepared.mk cs r.1 r.2)

end JCA.Front
