import JCA.LowerRun.Work

namespace JCA.LowerRun
open Words Normalize

variable {A X S : Type} {rank : S → Nat} {m : Nat}

theorem suffix_limit (i : Nat) (e : Expr A X) {j : Nat}
    (mem : Sum.inr j ∈ Gate.support (suffix i e)) : j ≤ i + e.length := by
  induction e generalizing i with
  | nil =>
    simp [suffix,Gate.support,Gate.names] at mem
    simp [mem]
  | cons a e ih =>
    rw [List.length_cons]
    cases a <;> simp [-List.mem_flatMap,suffix,Gate.support,Gate.names] at mem
    all_goals
      rcases mem with rfl | rfl | h
      · omega
      · omega
      · have := ih (i+1) h
        omega

theorem emit_limit (i : Nat) (es : System A X) {j : Nat}
    (mem : Sum.inr j ∈ Gate.support (emit i es)) : j ≤ i + (emit i es).length := by
  induction es generalizing i with
  | nil => contradiction
  | cons p es ih =>
    obtain ⟨e,f⟩ := p
    let k := i+(e.length+1)
    simp only [emit,List.length_cons,List.length_append,length_suffix]
    simp only [emit,Gate.support,List.flatMap_cons,List.flatMap_append,Gate.names,
      List.mem_append,List.mem_cons,List.not_mem_nil,or_false,Sum.inr.injEq] at mem
    rcases mem with (rfl | rfl) | ((h | h) | h)
    · omega
    · omega
    · have := suffix_limit i e h
      omega
    · have := suffix_limit k f h
      omega
    · have := ih (i+(e.length+1)+(f.length+1)) h
      omega

/-- Keep the original indices and shift the new ones past them.
    A spare slot lets this function be total for empty inputs too. -/
def offset (m k : Nat) : Fin m ⊕ Nat → Fin (m+k+1)
  | .inl x => ⟨x.val,by omega⟩
  | .inr j => ⟨m + min j k,by omega⟩

theorem offset_ok (es : System A (Fin m)) :
    Faithful (emit 0 es) (offset m (emit 0 es).length) := by
  have limit {j : Nat} (mem : Sum.inr j ∈ Gate.support (emit 0 es)) :
      min j (emit 0 es).length = j :=
    Nat.min_eq_left (by simpa using emit_limit 0 es mem)
  rintro (x|i) hx (y|j) hy eq
  all_goals
    have same := congrArg Fin.val eq
    simp only [offset] at same
    simp <;> first | omega | rw [limit hx,limit hy] at same; omega

variable (s : Signature rank)

/-- The variant for finite, already numbered word systems. -/
def fixed (es : System (Letter rank) (Fin m)) : Instance rank :=
  let gs := emit 0 es
  assemble s (m + gs.length + 1) (offset m gs.length) gs

theorem fixed_iff (mono : ∀ a, rank a ≤ 1) (es : System (Letter rank) (Fin m)) :
    HasAnswer (fixed s es).D (fixed s es).C ↔ Solvable es :=
  (assemble_iff s mono (offset_ok es)).trans (normalize es)

theorem fixed_size (es : System (Letter rank) (Fin m)) :
    let l := m + es.length + symbols es
    (fixed s es).n ≤ 6 + 12*l ∧ (fixed s es).rows.size ≤ 7 + 18*l := by
  have info := dimensions s (offset m (emit 0 es).length) (emit 0 es)
  have h := (shape es).1
  simp only [fixed,width,size] at h info ⊢
  omega

def fastBudget (l : Nat) := 1503*l + 571

open Polynomial in
def fastGrowth : Growth fastBudget := plus (times (constant 1503) linear) (constant 571)

theorem fastDegree : fastGrowth.degree = 1 := rfl

/-- A variable identifier takes a tag test, a comparison, an addition
    and a cast. The suffix index limit is established by counting gates. -/
def fast (es : System (Letter rank) (Fin m)) :
    DAG.Run (fixed s es) (fastBudget (m + es.length + symbols es)) :=
  let gs := Meter.normalize 0 es
  let k := Meter.length gs.result
  let a := Meter.build s (f := offset m k.result) (d := 4)
    (fun x => ⟨offset m k.result x,4,rfl,Nat.le_refl _⟩) gs.result
  ⟨a.result,gs.ticks+k.ticks+a.ticks+2,
    by rw [a.correct,k.correct,gs.correct]; rfl,
    by
      have len : gs.result.length ≤ 3*size es := by rw [gs.correct]; exact (shape es).1
      have hk := k.bound
      have hkr : k.result = gs.result.length := k.correct
      have hg := gs.bound
      have ha := a.bound
      simp only [Meter.assembleCost,table_cost] at ha
      unfold Meter.cost at hg
      simp only [fastBudget,size] at len hg ⊢
      omega⟩

end JCA.LowerRun
