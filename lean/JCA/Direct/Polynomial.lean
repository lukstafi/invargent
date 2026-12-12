import JCA.Direct.Size
import JCA.Polynomial
import JCA.Unary.GuardWitness

namespace JCA.Direct
open Words Monadic Normalize Polynomial

def manyBound (l : Nat) := 36 * formula l + 77 * copies l + 2 * tokens l + l

def satBound (l : Nat) := Unary.Guarded.count (formula l) (formula l)
  (2 * copies l + tokens l) (copies l + l)

def singleBound (l : Nat) := 28 * satBound l

private def formulaGrowth : Growth formula := by
  change Growth (fun l => formula l)
  simp only [formula,overhead,rowSpan]
  repeat' first | exact linear | exact constant _ | apply plus | apply times

private def copiesGrowth : Growth copies := times linear (times linear linear)
private def tokenGrowth : Growth tokens := plus linear (times (constant 2) linear)

private def largeGrowth : Growth manyBound :=
  plus (plus (plus (times (constant 36) formulaGrowth) (times (constant 77) copiesGrowth))
    (times (constant 2) tokenGrowth)) linear

private def smallGrowth : Growth satBound := by
  change Growth (fun l => satBound l)
  simp only [satBound,Unary.Guarded.count,Unary.CNF.clauseCount,Unary.CNF.width]
  repeat' first | exact linear | exact formulaGrowth | exact copiesGrowth | exact tokenGrowth | exact constant _ | apply plus | apply times

set_option maxRecDepth 4096 in
theorem many_degree (l : Nat) : manyBound l ≤ manyBound 1 * (l+1)^5 := largeGrowth.le l

set_option maxRecDepth 4096 in
theorem sat_degree (l : Nat) : satBound l ≤ satBound 1 * (l+1)^6 := smallGrowth.le l

set_option maxRecDepth 4096 in
theorem single_degree (l : Nat) : singleBound l ≤ singleBound 1 * (l+1)^6 :=
  (times (constant 28) smallGrowth).le l

variable {A B X : Type} {m : Nat}

def cells (es : System A (Fin m)) := m + es.length + symbols es

structure Fits (l : Nat) (cs : CNF B) (gs : List (Guard A X B)) (es : System A X) : Prop where
  logic : span cs ≤ formula l
  links : gs.length ≤ copies l
  space : guardSymbols gs ≤ 2 * gs.length
  eqs : es.length ≤ l
  size : symbols es ≤ tokens l

variable {l : Nat} {cs : CNF B} {gs : List (Guard A X B)} {es : System A X}

theorem Fits.many [DecidableEq A] [DecidableEq B] [DecidableEq X]
    (bound : Fits l cs gs es) (a b : A) :
    cells (Words.number (guardSystem a b cs gs es)) ≤ manyBound l := by
  obtain ⟨logic,links,space,eqs,sz⟩ := bound
  obtain ⟨m,k⟩ := number_count (guardSystem a b cs gs es)
  have names := pool_bound (guardSystem a b cs gs es)
  obtain ⟨eq,sy⟩ := guard_count a b cs gs es
  rw [cells,m,k,manyBound]
  unfold span at logic
  omega

theorem Fits.cost (bound : Fits l cs gs es) :
    Unary.Guarded.cost cs gs es ≤ satBound l := by
  obtain ⟨logic,links,space,eqs,sz⟩ := bound
  unfold span at logic
  apply Unary.Guarded.count_mono
  · omega
  · omega
  · unfold Unary.Guarded.total; omega
  · omega

theorem Fits.single [Subsingleton A] [DecidableEq B] [DecidableEq X]
    (bound : Fits l cs gs es) (a : A) :
    cells (Words.number (Unary.Guarded.reduce a cs gs es)) ≤ singleBound l := by
  obtain ⟨h,k,t⟩ := Unary.Guarded.numbered_size a cs gs es
  rw [cells,k,t,h,singleBound]
  have := bound.cost
  omega

end JCA.Direct

namespace JCA.Direct
open Monadic Words
variable {S I : Type} {rank : S → Nat} {n : Nat} [DecidableEq S]
    (U : Fin n → Prop) [DecidablePred U] (mono : Mono rank)
    (alphabet : List S) (is : List I) (D C : I → Constraint rank (Fin n))

theorem fits :
    let ts := leaves rank alphabet n
    Fits (size alphabet is D C) (clauses U mono ts is D C) (guards ts is) (plain U mono is D C) := by
  intro ts
  have small : ts.length ≤ alphabet.length + n := by
    simp only [ts,leaves,List.length_append,List.length_map,names,List.length_ofFn]
    exact Nat.add_le_add_right (List.length_filterMap_le ..) _
  obtain ⟨eqs,sy⟩ := plain_size U mono is D C
  unfold size
  refine ⟨span_clauses _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega),
    ?_,guards_size ..,by omega,?_⟩
  · rw [guards_length,copies]
    exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))
  · rw [tokens]; omega

variable [DecidableEq I]

theorem many_size (a b : Letter rank) :
    cells (many U mono alphabet is D C a b) ≤
      manyBound 1 * (size alphabet is D C + 1)^5 :=
  Nat.le_trans ((fits U mono alphabet is D C).many a b) (many_degree _)

variable [Subsingleton (Letter rank)]

theorem single_size (a : Letter rank) :
    cells (single U mono alphabet is D C a) ≤
      singleBound 1 * (size alphabet is D C + 1)^6 :=
  Nat.le_trans ((fits U mono alphabet is D C).single a) (single_degree _)

theorem sat_size :
    (sat U mono alphabet is D C).length ≤
      satBound 1 * (size alphabet is D C + 1)^6 := by
  unfold sat
  rw [Unary.Guarded.compile_size]
  exact Nat.le_trans (fits U mono alphabet is D C).cost (sat_degree _)

theorem tiny (a : Letter rank) (A : Alphabet rank) (all : ∀ s, s ∈ alphabet)
    (cover : ∀ i, i ∈ is) :
    (∃ τ, Satisfies τ (single U mono alphabet is D C a) ∧ ∀ i, (τ i).length ≤ 2) ↔
      HasPrefixAnswer U D C :=
  (Unary.Guarded.tiny_iff a _ _ _).trans (guarded_iff (listed all) cover A)

end JCA.Direct
