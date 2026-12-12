import JCA.OffsetRun.PrefixLower
import JCA.Monadic.Controls

namespace JCA.OffsetRun.Families
open Words.Controls Monadic

/-- Each coordinate occurs in its own row. Replacing x with g(x) on
    the right turns a reflexive equation into a fixed-point demand. -/
def D {n : Nat} (_ : Fin n) : Constraint rank (Fin n) := []
def C (ok : Bool) {n : Nat} (i : Fin n) : Constraint rank (Fin n) :=
  [⟨.hole i,if ok then .hole i else Words.step sig.g (.hole i)⟩]

theorem answer (n : Nat) (ok : Bool) :
    HasAnswer (D (n := n+1)) (C ok) ↔ ok = true := by
  constructor
  · rintro ⟨H,E,h⟩
    obtain ⟨⟨v,m,d⟩,all⟩ := h 0
    have eq := all v m d _ (.head _)
    cases ok with
    | true => rfl
    | false =>
      have bad : v 0 = Words.next sig.g (v 0) := eq
      exact (Nat.ne_of_lt (Words.grows sig.g (v 0)) (congrArg Tree.nodes bad)).elim
  · rintro rfl
    refine ⟨Empty,[],fun _ => ?_⟩
    exact ⟨⟨fun _ => sig.base,⟨Empty.elim,by simp [Holds]⟩,by simp [D,Holds]⟩,
      by simp [C,Holds]⟩

def input (n : Nat) (ok : Bool) := Direct.size [false,true] (names n) D (C ok)
def output (n : Nat) (ok : Bool) :=
  prefixExecute sig (fun _ => False) mono [false,true] (names n) D (C ok)

theorem scale (n : Nat) (ok : Bool) :
    input n ok = (if ok then 6 else 7)*n + 2 := by
  have rows (is : List (Fin n)) :
      Monadic.input is D (C ok) + Monadic.count is D (C ok) =
      (if ok then 3 else 4)*is.length := by
    induction is with
    | nil => simp [Monadic.input,Monadic.count]
    | cons i is ih =>
      cases ok <;> simp only [Monadic.input,Monadic.count,List.map_cons,List.sum_cons,
        List.length_cons] at ih ⊢ <;>
        simp [D,C,Colouring.written,Colouring.size,Words.step_size] at ih ⊢ <;> omega
  have h := rows (names n)
  have size : (names n).length = n := List.length_ofFn
  simp only [input,Direct.size,List.length_cons,List.length_nil,size] at h ⊢
  cases ok <;> simp at h ⊢ <;> omega

theorem large (n : Nat) (ok : Bool) :
    let k := n+1
    let out := output k ok
    input k ok ≤ 7*k+2 ∧
    6*k^40 ≤ out.2 ∧ k^40 ≤ out.1.size [false,true] ∧ (out.1.Yes ↔ ok = true) := by
  intro k
  have yes := (plain_reduction sig mono [false,true] (names k) D (C ok)
    Controls.alphabet Controls.listedAll named mono [false,true]).2.2
  have h := forty sig (fun _ => False) mono [false,true] (names k) D (C ok)
    List.length_ofFn [false,true]
  refine ⟨?_,h.1,h.2,yes.trans (answer n ok)⟩
  rw [scale]
  cases ok <;> simp <;> omega

end JCA.OffsetRun.Families
