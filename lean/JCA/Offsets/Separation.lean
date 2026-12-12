import JCA.Offsets.Double
import JCA.OffsetRun.Size

namespace JCA.Offsets.Double
open Words Certificate OffsetRun
variable {S B : Type} {rank : S → Nat} (s : Signature rank) (n : Nat)

def output := convert (build s (gates n))

theorem numbered_yes : (output s n).Yes :=
  (convert_iff s.base _ rfl).mpr (yes n s)

theorem numbered_forced (mono : Monadic.Mono rank)
    {E : Constraint rank (Fin (width (output s n).n) ⊕ B)} {nodes}
    (closed : Closed nodes) (written : Contains nodes E)
    (answer : Answers (output s n).D (output s n).C (projects E)) :
    2^n ≤ (nodes.filter built).length := by
  let p := build s (gates n)
  have hd : (output s n).D = place slot ∘ p.d := by funext b; cases b <;> rfl
  have hc : (output s n).C = place slot ∘ p.c := by funext b; cases b <;> rfl
  obtain ⟨a,sat,d⟩ := (answer false).1
  obtain ⟨f,small,le⟩ := small_model ⟨s.a,s.arity⟩ closed written sat
  obtain ⟨P,showP⟩ := presents_of_sat small
  rw [hd,hc,showP.eq] at answer
  let Q := P ∘ slot (n := p.n)
  have win : Answers p.d p.c (projects (graph (wires p.n) Q)) := by
    rw [(graph_presents listed Q).eq]
    exact (on_pattern slot p.d p.c P).mp answer
  let u := a ∘ slot (n := p.n)
  have low : Holds (meet rank p.n) u := by
    rw [hd] at d
    simpa only [Function.comp_apply,place,holds_map,Pattern.eval] using d
  have hit : Holds (meet rank p.n) (f ∘ u) :=
    (meet_iff _).mpr fun i j => congrArg f ((meet_iff _).mp low i j)
  have mem : projects (graph (wires p.n) Q) (f ∘ u) := by
    rw [(graph_presents listed Q).eq]
    obtain ⟨θ,h⟩ := (showP _).mp small
    exact ⟨θ,fun i => h (slot i)⟩
  have eq := (unique n _).mp (observed s (gates n).get mono win mem hit)
  have atLast := congrFun eq (Fin.last n).castSucc
  rw [values,Fin.lastCases_castSucc,Fin.val_last] at atLast
  rw [← atLast]
  apply Nat.sub_le_iff_le_add.mpr
  exact Nat.le_trans (nodes_le mono _) (le _)

end JCA.Offsets.Double


namespace JCA.Offsets.Double
open Words Certificate OffsetRun Polynomial
variable {S : Type} {rank : S → Nat} (s : Signature rank) (alphabet : List S)

def allowance (a n : Nat) := a + space (n+2+(n+2)) + 1

def allowanceGrowth (a : Nat) : Growth (allowance a) :=
  plus (plus (constant a) (by
    change Growth (fun n => space (n+2+(n+2)))
    simp only [space,width,peak,mark,radix,span,count]
    repeat' first | exact linear | exact constant _ | apply plus | apply times)) (constant 1)

set_option maxRecDepth 4096 in
theorem cost (n : Nat) : (output s n).size alphabet + 1 ≤
    allowance alphabet.length 1 * (n+1)^8 := by
  apply Nat.le_trans _ ((allowanceGrowth alphabet.length).le n)
  have h := build_size s (gates n) alphabet
  rw [length] at h
  exact Nat.succ_le_succ h

/-- For every proposed polynomial bound in the written input size
    there is a positive instance whose every answer graph exceeds it. -/
theorem separation (mono : Monadic.Mono rank) (c d : Nat) :
    ∃ n, (output s n).Yes ∧
      ∀ {B : Type} {E : Constraint rank (Fin (width (output s n).n) ⊕ B)} {nodes},
      Closed nodes → Contains nodes E →
      Answers (output s n).D (output s n).C (projects E) →
      c * ((output s n).size alphabet + 1)^d < (nodes.filter built).length := by
  obtain ⟨n,h⟩ := outrun (c * (allowance alphabet.length 1)^d) (8*d)
  refine ⟨n,numbered_yes s n,fun closed written answer => ?_⟩
  apply Nat.lt_of_lt_of_le _ (numbered_forced s n mono closed written answer)
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (cost s alphabet n) d))
  rw [Nat.mul_pow,← Nat.pow_mul,← Nat.mul_assoc]
  exact h

end JCA.Offsets.Double
