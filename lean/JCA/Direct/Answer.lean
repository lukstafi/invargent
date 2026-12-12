import JCA.Direct.Polynomial
import JCA.Decision.Finite

namespace JCA.Direct
open Monadic Words
variable {S I : Type} {rank : S → Nat} {n : Nat}
    (U : Fin n → Prop) [DecidablePred U]
    (ts : List (Tip (Const rank) n))

def tipsOf (v : Wire (Const rank) I n → Bool) : Tips rank n :=
  fun x => (ts.find? (fun t => v (.tip x t))).getD (.inr x)

theorem tips_eq {v : Wire (Const rank) I n → Bool} {tips}
    (all : ∀ t, t ∈ ts) (sel : Selects v tips) : tipsOf ts v = tips := by
  funext x
  unfold tipsOf
  cases h : ts.find? _ with
  | some t =>
    have mem := List.find?_some h
    exact ((sel.2 x t).mp mem).symm
  | none =>
    have yes := (sel.2 x (tips x)).mpr rfl
    have no := List.find?_eq_none.mp h (tips x) (all _)
    simp [yes] at no

variable [DecidableEq S] (σ : Assign (Letter rank) I n) (v : Wire (Const rank) I n → Bool)

def result := Decision.Finite.emit U (tuple U (tipsOf ts v) (common σ))

variable {U ts σ v} {mono : Mono rank} {is : List I} {D C : I → Constraint rank (Fin n)}
    (A : Alphabet rank) (all : ∀ t, t ∈ ts) (cover : ∀ i, i ∈ is)
include all cover A

theorem pattern_ok (ok : Good U mono ts is D C σ v) :
    let P := tuple U (tipsOf ts v) (common σ)
    Fresh U P ∧ Answers D C (inst P) := by
  obtain ⟨tips,sel,h,works⟩ := Direct.read all cover ok
  rw [tips_eq ts all sel]
  exact ⟨(test_iff ..).mp h,
    (answer_iff mono U _ _ D C A).mpr fun i => ⟨(works i).1,_,(works i).2⟩⟩

theorem result_ok (ok : Good U mono ts is D C σ v) :
    JCA.Valid U (result U ts σ v) ∧ Answers D C (projects (result U ts σ v)) := by
  obtain ⟨legal,h⟩ := pattern_ok A all cover ok
  rw [result,Decision.Finite.emit_eq _ _ legal,(presentation_exact _ _).eq]
  exact ⟨presentation_valid _ _ legal,h⟩

end JCA.Direct

namespace JCA.Direct
open Words Monadic
variable {S I : Type} {rank : S → Nat} {n : Nat} [DecidableEq S] [DecidableEq I]
    (U : Fin n → Prop) [DecidablePred U] (mono : Mono rank)
    (alphabet : List S) (is : List I) (D C : I → Constraint rank (Fin n))

def beforeNumbering (a b : Letter rank) :=
  let ts := leaves rank alphabet n
  guardSystem a b (clauses U mono ts is D C) (guards ts is) (plain U mono is D C)

def fromWords (a b : Letter rank)
    (τ : Fin (pool (beforeNumbering U mono alphabet is D C a b)).length → List (Letter rank)) :=
  let ρ := Number.names (pool (beforeNumbering U mono alphabet is D C a b)) τ
  result U (leaves rank alphabet n) (fun x => ρ (.original x)) (Switch.decode ρ)

variable (A : Alphabet rank) (all : ∀ s, s ∈ alphabet) (cover : ∀ i, i ∈ is)
include A all cover

theorem fromWords_ok (a b : Letter rank) (ne : a ≠ b)
    {τ} (ok : Satisfies τ (many U mono alphabet is D C a b)) :
    let E := fromWords U mono alphabet is D C a b τ
    JCA.Valid U E ∧ Answers D C (projects E) := by
  let es := beforeNumbering U mono alphabet is D C a b
  have h : Satisfies (Number.names (pool es) τ) es := by
    intro e m
    rw [← Number.read,← Number.read]
    exact ok _ (List.mem_map_of_mem m)
  exact result_ok (mono := mono) A (listed all) cover (Switch.extract ne _ h)

variable [Subsingleton (Letter rank)]

def fromBits (bs : List Bool) :=
  let ts := leaves rank alphabet n
  let output := Unary.Links.extract (clauses U mono ts is D C) (guards ts is)
    (plain U mono is D C) (Unary.CNF.lookup bs)
  result U ts output.1 output.2

theorem fromBits_ok {bs} (ok : Unary.CNF.check (sat U mono alphabet is D C) bs) :
    let E := fromBits U mono alphabet is D C bs
    JCA.Valid U E ∧ Answers D C (projects E) :=
  result_ok (mono := mono) A (listed all) cover
    (Unary.Links.check_sound _ _ _ (simple is _) ok)

theorem certificate :
    HasPrefixAnswer U D C ↔
      ∃ bs, bs.length ≤ 3 * satBound 1 * (size alphabet is D C + 1)^5 ∧
        Unary.CNF.check (sat U mono alphabet is D C) bs := by
  rw [← prefix_sat U mono alphabet is D C A all cover]
  constructor
  · intro yes
    have within : Unary.CNF.Within (3 * (sat U mono alphabet is D C).length)
        (sat U mono alphabet is D C) := by
      unfold sat
      rw [Unary.Links.compile_size]
      apply Unary.Links.compile_bound
    obtain ⟨bs,eq,h⟩ := (Unary.CNF.exact within).mp yes
    refine ⟨bs,?_,h⟩
    rw [eq,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (sat_size ..)
  · rintro ⟨bs,_,ok⟩
    exact ⟨_,((Unary.CNF.check_iff ..).mp ok).2⟩

end JCA.Direct
