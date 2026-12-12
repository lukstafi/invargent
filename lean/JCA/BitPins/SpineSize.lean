import JCA.BitPins.Spine

namespace JCA.BitPins.Spine
open Pattern LinearExamples
open Partition (Instance names names_size constant_sum)
variable {S : Type} {rank : S → Nat} (M : Markers rank) (R : Instance)

private theorem twice_sum (n w a r : Nat) (h : n ≤ w) :
    2 * (List.ofFn (fun x : Fin w => if x.val < n then 1 + (a+x.val+1)*r else 1)).sum =
      2*w + n*(2*a+n+1)*r := by
  induction n generalizing w a with
  | zero => simp [ones]
  | succ n ih =>
    cases w with
    | zero => contradiction
    | succ w =>
      rw [List.ofFn_succ,List.sum_cons,Nat.mul_add]
      simp only [Fin.val_zero,Nat.zero_lt_succ,↓reduceIte,Nat.add_zero,Fin.val_succ,
        Nat.succ_lt_succ_iff,show ∀ i : Fin w, a+i.val.succ = (a+1)+i.val from fun i => by omega]
      rw [ih w (a+1) (Nat.le_of_succ_le_succ h)]
      simp only [Nat.succ_mul,Nat.mul_succ,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
      omega

theorem complete_weight : weight (names R.width) (complete M R) = R.width := by
  simp [weight,complete,Colouring.size_lift,base_nodes,constant_sum]

theorem marked_weight (pos : 0 < rank M.b) :
    2 * weight (names R.width) (marked M R) =
      2*R.width + R.inputs.length*(R.inputs.length+1)*rank M.b := by
  have eq (x : R.Var) :
      Colouring.size (marked M R x) =
        if x.val < R.inputs.length then 1 + (x.val+1)*rank M.b else 1 := by
    rw [marked,probe]
    split
    · rw [Colouring.size_lift,values,M.spine_nodes pos]
    · rfl
  simp only [weight,eq,names,Binary.map_ofFn,id_eq]
  simpa using twice_sum R.inputs.length R.width 0 (rank M.b) (Nat.le_add_right _ _)

def size := Colouring.total R.width (R.D rank) (R.C rank) +
  ((pair M R).length + volume (names R.width) (pair M R))

theorem exact_size (pos : 0 < rank M.b) :
    size M R = 3*(R.width+(R.D rank).length+(R.C rank).length) + 2 +
      R.inputs.length*(R.inputs.length+1)*rank M.b / 2 := by
  simp only [size,row_size,volume,pair,List.length_cons,List.length_nil,List.map_cons,
    List.map_nil,List.sum_cons,List.sum_nil,complete_weight]
  have h := marked_weight M R pos
  omega

structure RestrictedInput : Prop where
  variables : ∀ e ∈ R.D rank ++ R.C rank, ∃ x y, e = ⟨hole x,hole y⟩
  length : (pair M R).length = 2
  independent : Independent (coords R.width).items (pair M R)
  first : (pair M R).head? = some (fun _ => lift M.base)
  last : (pair M R).getLast? = some (marked M R)
  fixes : ∀ x, R.U x → marked M R x = lift (M.spine (x.val+1))
  free : ∀ x, ¬R.U x → marked M R x = hole x

theorem restrictions : RestrictedInput M R :=
  ⟨fun _ h => R.no_symbols rank (List.mem_append.mp h),rfl,linear M R,rfl,rfl,
    fun _ h => if_pos h,fun _ h => if_neg h⟩

variable {R} (pos : 0 < rank M.b) (promise : R.Three)
include pos promise

theorem size_bound :
    size M R ≤ 12*unary R + 2 + unary R*(unary R+1)*rank M.b / 2 := by
  have n : R.inputs.length ≤ unary R := by
    rw [R.counts.1,Nat.mul_succ,unary,R.total,promise.number]
    omega
  have width : R.width + (R.D rank).length + (R.C rank).length ≤ 4*unary R :=
    (promise.size rank).2.2
  rw [exact_size M R pos]
  apply Nat.add_le_add (by omega)
  have le : R.inputs.length*(R.inputs.length+1)*rank M.b ≤ unary R*(unary R+1)*rank M.b :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul n (Nat.succ_le_succ n))
  omega

theorem lower :
    (Plain (R.D rank) (R.C rank) (pair M R) ↔ R.Triples) ∧
    RestrictedInput M R ∧ size M R ≤ 12*unary R + 2 + unary R*(unary R+1)*rank M.b / 2 :=
  ⟨(reduction M R pos).trans promise.iff_feasible.symm,restrictions M R,size_bound M pos promise⟩

omit pos promise in
theorem every_signature (t : Tree rank) (g : S) (h : 0 < rank g) :
    ∃ N : Markers rank, N.b = g ∧ ∀ R : Instance, R.Three →
      (Plain (R.D rank) (R.C rank) (pair N R) ↔ R.Triples) ∧
      RestrictedInput N R ∧ size N R ≤ 12*unary R + 2 + unary R*(unary R+1)*rank g / 2 := by
  obtain ⟨N,rfl⟩ := positive_markers t g h
  exact ⟨N,rfl,fun _ pr => lower N h pr⟩

end JCA.BitPins.Spine
