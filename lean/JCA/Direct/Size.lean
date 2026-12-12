import JCA.Direct.Reduction
import JCA.Direct.Span
import JCA.Monadic.Written

namespace JCA.Direct
open Words Monadic Normalize

def formula (l : Nat) := overhead l l + l * rowSpan l l l l
def copies (l : Nat) := l * (l * l)
def tokens (l : Nat) := l + 2 * l

variable {A X B S I : Type} {rank : S → Nat} {n : Nat}
    (U : Fin n → Prop) [DecidablePred U] (mono : Mono rank)
    (ts : List (Tip (Const rank) n)) (is : List I) (D C : I → Constraint rank (Fin n))

def size (alphabet : List S) (is : List I) (D C : I → Constraint rank (Fin n)) :=
  n + (alphabet.length + n) + is.length + input is D C + count is D C

private theorem member_le {a : Nat} {xs : List Nat} (mem : a ∈ xs) : a ≤ xs.sum := by
  induction xs with
  | nil => contradiction
  | cons b xs ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp mem with rfl|m
    · omega
    · exact Nat.le_trans (ih m) (Nat.le_add_left ..)

theorem span_clauses [DecidableEq S] {l : Nat} (hn : n ≤ l) (ht : ts.length ≤ l)
    (hi : is.length ≤ l) (he : count is D C ≤ l) :
    span (clauses U mono ts is D C) ≤ formula l := by
  rw [formula,clauses,span_append]
  apply Nat.add_le_add
  · refine Nat.le_trans (span_choices ts U) ?_
    unfold overhead
    repeat' first | exact hn | exact ht | exact Nat.le_refl _ | apply Nat.add_le_add | apply Nat.mul_le_mul
  · apply Nat.le_trans _ (Nat.mul_le_mul_right _ hi)
    have one (i) (m : i ∈ is) :
        span (topology ts i (arcs mono (D i)) (arcs mono (C i))) ≤ rowSpan l l l l := by
      have le : (D i).length + (C i).length ≤ count is D C :=
        member_le (List.mem_map.mpr ⟨i,m,rfl⟩)
      refine Nat.le_trans (span_topology ..) ?_
      simp only [arcs,List.length_map,rowSpan]
      have hd : (D i).length ≤ l := by omega
      have hc : (C i).length ≤ l := by omega
      repeat' first | exact hn | exact ht | exact hd | exact hc | exact Nat.le_refl _ | apply Nat.add_le_add | apply Nat.mul_le_mul
    clear he hi
    induction is with
    | nil => simp
    | cons i is ih =>
      rw [List.flatMap_cons,span_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
      exact Nat.add_le_add (ih fun x m => one x (.tail _ m)) (one i (.head _))

theorem flat_length (xs : List X) (f : X → List B) {k : Nat}
    (h : ∀ x, (f x).length = k) : (xs.flatMap f).length = xs.length * k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,h,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem guards_length : (guards ts is).length = is.length * (n * ts.length) := by
  apply flat_length
  intro i
  rw [connections,flat_length _ _ (k := ts.length) (fun _ => List.length_map _)]
  simp [names]

theorem guard_space (gs : List (Guard A X B))
    (h : ∀ g ∈ gs, g.lhs.length + g.rhs.length ≤ 2) :
    guardSymbols gs ≤ 2 * gs.length := by
  induction gs with
  | nil => exact Nat.le_refl _
  | cons g gs ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm]
    exact Nat.add_le_add (h g (.head _)) (ih fun x m => h x (.tail _ m))

theorem guards_size : guardSymbols (guards ts is) ≤ 2 * (guards ts is).length := by
  apply guard_space
  intro g m
  obtain ⟨i,_,h⟩ := List.mem_flatMap.mp m
  obtain ⟨x,_,h⟩ := List.mem_flatMap.mp h
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp h
  cases t <;> simp [connection]

theorem word_size (p : Pattern rank (Fin n)) (i : I) :
    (word U i (flatten mono p)).length ≤ Colouring.size p + 1 := by
  rw [← written_length mono]
  obtain ⟨w,z|x⟩ := flatten mono p
  · simp [word]; omega
  · by_cases u : U x <;> simp [word,u] <;> omega

theorem equation_size (es : Constraint rank (Fin n)) (i : I) :
    symbols (equations U mono i es) ≤ Colouring.written es + 2 * es.length := by
  induction es with
  | nil => exact Nat.le_refl _
  | cons e es ih =>
    have := word_size U mono e.lhs i
    have := word_size U mono e.rhs i
    simp only [symbols,equations,Colouring.written,List.map_cons,List.sum_cons,List.length_cons] at *
    omega

theorem plain_size :
    (plain U mono is D C).length = count is D C ∧
    symbols (plain U mono is D C) ≤ input is D C + 2 * count is D C := by
  induction is with
  | nil => exact ⟨rfl,Nat.le_refl _⟩
  | cons i is ih =>
    have := equation_size U mono (D i) i
    have := equation_size U mono (C i) i
    simp only [plain,List.flatMap_cons,List.length_append,symbols_append,equations,List.length_map,
      count,input,List.map_cons,List.sum_cons] at *
    omega

end JCA.Direct
