import InvarGenT.Linear.Eliminate

namespace InvarGenT.Linear
open Indexed

/-- A Farkas certificate exhibits a nonnegative linear combination
    of the supplied inequalities with a negative constant as result.
    This representation records the order of additions as well. -/
inductive Combination where
  | source (i : Nat)
  | mix (m n : Nat) (a b : Combination)
deriving Repr, DecidableEq

namespace Combination

def replay (rs : Rows) : Combination → Option Row
  | .source i => rs[i]?
  | .mix m n a b =>
    match replay rs a,replay rs b with
    | some p,some q => some ((p.scale m).add (q.scale n))
    | _,_ => none

theorem replay_sound {rs : Rows} {ρ : Val} (ok : Satisfies ρ rs)
    {c : Combination} {r : Row} (trace : c.replay rs = some r) : r.Holds ρ := by
  induction c generalizing r with
  | source i => exact ok _ (List.mem_of_getElem? trace)
  | mix m n a b ih jh =>
    rw [replay] at trace
    split at trace
    · rename_i p q hp hq
      cases trace
      exact Row.add_holds ρ (Row.scale_holds ρ (Int.ofNat_nonneg _) (ih hp))
        (Row.scale_holds ρ (Int.ofNat_nonneg _) (jh hq))
    · contradiction

def check (rs : Rows) (c : Combination) :=
  match c.replay rs with
  | some p => p.absurd
  | none => false

theorem sound {rs : Rows} {c : Combination} (h : c.check rs) (ρ : Val) :
    ¬ Satisfies ρ rs := by
  unfold check at h
  split at h
  · rename_i r eq
    exact fun ok => Row.absurd_false h (replay_sound ok eq)
  · contradiction

/-- The coefficient of the i-th original inequality. -/
def weight (i : Nat) : Combination → Nat
  | .source j => if i = j then 1 else 0
  | .mix m n a b => m * weight i a + n * weight i b

def total (ρ : Val) (rs : Rows) (c : Combination) :=
  (rs.zipIdx.map fun (p,i) => (c.weight i : Int) * p.eval ρ).sum

private theorem sum_zero (xs : List Int) (h : ∀ x ∈ xs, x = 0) : xs.sum = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.sum_cons,h x (.head _),ih (fun _ m => h _ (.tail _ m))]
    rfl

private theorem source_aux {rs : Rows} {i : Nat} {r : Row} (m : rs[i]? = some r)
    (ρ : Val) (k : Nat) :
    ((rs.zipIdx k).map fun (p,j) =>
      ((Combination.source (i+k)).weight j : Int) * p.eval ρ).sum = r.eval ρ := by
  induction rs generalizing i k with
  | nil => simp at m
  | cons a rs ih =>
    cases i with
    | zero =>
      simp at m
      subst r
      have zero : ((rs.zipIdx (k+1)).map fun (p,j) =>
          ((Combination.source k).weight j : Int) * p.eval ρ).sum = 0 := by
        apply sum_zero
        intro z hz
        obtain ⟨⟨b,j⟩,hm,rfl⟩ := List.mem_map.mp hz
        have hj := (List.mem_zipIdx hm).1
        simp [weight,show j ≠ k by omega]
      simp only [List.zipIdx_cons,List.map_cons,List.sum_cons,Nat.zero_add,zero]
      simp [weight]
    | succ i =>
      rw [List.getElem?_cons_succ] at m
      simp only [List.zipIdx_cons,List.map_cons,List.sum_cons]
      rw [show i+1+k = i+(k+1) by omega,ih m (k+1)]
      simp [weight,show k ≠ i+(k+1) by omega]

theorem total_eq {rs : Rows} {c : Combination} {r : Row} (h : c.replay rs = some r) (ρ : Val) :
    c.total ρ rs = r.eval ρ := by
  induction c generalizing r with
  | source i => simpa [total] using source_aux (i := i) h ρ 0
  | mix m n a b ih jh =>
    rw [replay] at h
    split at h
    · rename_i p q hp hq
      cases h
      rw [Row.eval_add,Row.eval_scale,Row.eval_scale,← ih hp,← jh hq]
      unfold total
      generalize rs.zipIdx = ps
      induction ps with
      | nil => simp
      | cons z zs hz =>
        obtain ⟨x,i⟩ := z
        simp only [List.map_cons,List.sum_cons,hz]
        simp only [weight,Int.natCast_add,Int.natCast_mul,Int.add_mul,Int.mul_add,Int.mul_assoc]
        omega
    · contradiction

theorem negative {rs : Rows} {c : Combination} (h : c.check rs) (ρ : Val) :
    c.total ρ rs < 0 := by
  unfold check at h
  split at h
  · rename_i r e
    have no := Row.absurd_false (ρ := ρ) h
    rw [total_eq e]
    unfold Row.Holds at no
    omega
  · contradiction

end Combination
end InvarGenT.Linear
