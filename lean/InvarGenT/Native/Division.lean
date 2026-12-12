import InvarGenT.Native.Execution

namespace InvarGenT.Native.Division
open Runtime
variable {n d k : Int} {w : Nat}

/-- The implementation of div2 and div4 in the DSolve examples.
    tdiv and tmod use truncation toward zero. -/
def quotient (n d : Int) : Int :=
  if n < 0 ∧ n.tmod d ≠ 0 then n.tdiv d - 1 else n.tdiv d

def Band (d n k : Int) := d*k ≤ n ∧ n ≤ d*k + (d-1)

theorem floor_eq (hd : 0 < d) : quotient n d = n / d := by
  simp only [quotient, Int.tdiv_eq_ediv, Int.sign_eq_one_of_pos hd, Int.dvd_iff_tmod_eq_zero]
  split <;> split <;> omega

theorem band_iff (hd : 0 < d) : Band d n k ↔ quotient n d = k := by
  rw [floor_eq hd, Int.ediv_eq_iff_of_pos hd, Band, Int.mul_comm k d]
  omega

theorem truncation_iff (hd : 0 < d) :
    Band d n (n.tdiv d) ↔ 0 ≤ n ∨ d ∣ n := by
  rw [band_iff hd, quotient, Int.dvd_iff_tmod_eq_zero]
  split <;> omega

theorem quotient_fits (hd : 0 < d) (hn : Fits w n) : Fits w (quotient n d) := by
  have p : (0 : Int) < 2^w := Int.pow_pos (by decide)
  have large : (2 : Int)^w ≤ 2^w * d := by
    simpa using Int.mul_le_mul_of_nonneg_left (show 1 ≤ d by omega) (Int.le_of_lt p)
  rw [floor_eq hd, Fits, Int.le_ediv_iff_mul_le hd, Int.ediv_lt_iff_lt_mul hd, Int.neg_mul]
  unfold Fits at hn
  omega

/-- The correction branch is safe even at the smallest signed input.
    The two operands, the intermediate quotient, the remainder and the
    corrected result are representable. -/
theorem intermediates (hd : 0 < d) (fd : Fits w d) (hn : Fits w n) :
    Fits w (n.tdiv d) ∧ Fits w (n.tmod d) ∧ Fits w (quotient n d) := by
  have fq := quotient_fits hd hn
  refine ⟨?_,?_,fq⟩
  · by_cases h : 0 ≤ n
    · rwa [Int.tdiv_eq_ediv_of_nonneg h, ← floor_eq hd]
    · have pos : 0 ≤ (-n).tdiv d := Int.tdiv_nonneg (by omega) (by omega)
      rw [Int.neg_tdiv] at pos
      rw [quotient] at fq
      unfold Fits at fq fd ⊢
      split at fq <;> omega
  · have lo := Int.lt_tmod_of_pos n hd
    have hi := Int.tmod_lt_of_pos n hd
    unfold Fits at fd ⊢
    omega

/-- A primitive with the universal contract has exactly one admitted
    result index. This also supplies the existential package witness. -/
theorem unique (hd : 0 < d) (n : Int) :
    ∃ k, Band d n k ∧ ∀ j, Band d n j → j = k :=
  ⟨quotient n d,(band_iff hd).mpr rfl,fun _ h => ((band_iff hd).mp h).symm⟩

theorem div2 (n k : Int) : 2*k ≤ n ∧ n ≤ 2*k+1 ↔ quotient n 2 = k :=
  band_iff (by decide)

theorem div4 (n k : Int) : 4*k ≤ n ∧ n ≤ 4*k+3 ↔ quotient n 4 = k :=
  band_iff (by decide)

theorem controls :
    quotient (-1) 2 = -1 ∧ (-1 : Int).tdiv 2 = 0 ∧ ¬ Band 2 (-1) 0 ∧
    quotient (-5) 4 = -2 ∧ (-5 : Int).tdiv 4 = -1 ∧ ¬ Band 4 (-5) (-1) := by
  unfold Band
  decide

end InvarGenT.Native.Division

namespace InvarGenT.Native.Division
open Runtime
variable {n d : Int} {w : Nat} {V : Type} {heap : Heap V} {s : Config}
  {inv : Invariant}

/-- Truncated operations on words, followed by a signed subtraction
    only for a negative dividend with nonzero remainder. -/
def word (w : Nat) (n d : Int) : Int :=
  let q := wrap w (n.tdiv d)
  let r := wrap w (n.tmod d)
  if n < 0 ∧ r ≠ 0 then wrap w (q - 1) else q

theorem word_eq (hd : 0 < d) (fd : Fits w d) (hn : Fits w n) :
    word w n d = quotient n d := by
  obtain ⟨q,r,out⟩ := intermediates hd fd hn
  simp only [word,wrap_iff.mpr q,wrap_iff.mpr r,quotient] at *
  split <;> rename_i h
  · exact wrap_iff.mpr (by rwa [if_pos h] at out)
  · rfl

def universal (d : Int) : External := fun x a b =>
  x = 0 ∧ ∃ n k, a = .int n ∧ b = .int k ∧ Band d n k

def exactDiv (d : Int) : External := fun x a b =>
  x = 0 ∧ ∃ k, a = .int (d*k) ∧ b = .int k

def applyInt (heap : Heap V) (op : Int → Int) : Calls V := fun x u v =>
  x = 0 ∧ ∃ n, heap u = .integer n ∧ heap v = .integer (op n)

theorem universal_contract (hd : 0 < d) (fd : Fits s.w d) (rep : Represented s.w heap) :
    Contract inv (universal d) (s.view heap) (applyInt heap (word s.w · d)) := by
  rintro _ u v _ _ ⟨_,n,k,rfl,rfl,b⟩ good ⟨_,i,hi,hv⟩
  cases good.read (s.integer hi)
  change heap v = .integer (word s.w n d) at hv
  rw [word_eq hd fd (rep _ _ hi),(band_iff hd).mp b] at hv
  apply Has.close
  rw [s.integer hv]
  exact .integer _

theorem exact_contract (hd : 0 < d) (fd : Fits s.w d) (rep : Represented s.w heap) :
    Contract inv (exactDiv d) (s.view heap) (applyInt heap (fun n => wrap s.w (n.tdiv d))) := by
  rintro _ u v _ _ ⟨_,k,rfl,rfl⟩ good ⟨_,i,hi,hv⟩
  have eq := good.read (s.integer hi)
  change heap v = .integer (wrap s.w (i.tdiv d)) at hv
  rw [wrap_iff.mpr (intermediates hd fd (rep _ _ hi)).1,eq,Int.mul_tdiv_cancel_left k (by omega)] at hv
  apply Has.close
  rw [s.integer hv]
  exact .integer _

theorem exact_domain (d n : Int) :
    (∃ b, exactDiv d 0 (.int n) b) ↔ d ∣ n := by
  simp [exactDiv,Int.dvd_def]
  exact ⟨fun ⟨_,k,h,_⟩ => ⟨k,h⟩,fun ⟨k,h⟩ => ⟨_,k,h,rfl⟩⟩

def box (d n : Int) := Ty.data 1 [] [d,n]

def pack (d : Int) : Ctor where
  arity := 1
  Public := Int
  Hidden := Int
  result := box d
  datatype _ := ⟨1,_,_,rfl⟩
  guard := Band d
  field _ k _ := .int k

def existential (d : Int) : External := fun x a b =>
  x = 0 ∧ ∃ n, a = .int n ∧ b = box d n

def applyBox (heap : Heap V) (w : Nat) (d : Int) : Calls V := fun x u v =>
  ∃ z, applyInt heap (word w · d) x u z ∧ heap v = .block (pack d) (fun _ => z)

theorem existential_contract (hd : 0 < d) (fd : Fits s.w d) (rep : Represented s.w heap) :
    Contract inv (existential d) (s.view heap) (applyBox heap s.w d) := by
  rintro _ u v _ _ ⟨_,n,rfl,rfl⟩ good ⟨z,⟨_,i,hi,hz⟩,hv⟩
  cases good.read (s.integer hi)
  change heap z = .integer (word s.w n d) at hz
  rw [word_eq hd fd (rep _ _ hi)] at hz
  apply Has.close
  rw [s.block hv]
  refine .block (k := pack d) n (quotient n d) ((band_iff hd).mpr rfl) ?_
  intro _
  apply Has.close
  rw [s.integer hz]
  exact .integer _

/-- Every admissible opening agrees with the universal result index. -/
theorem opening {v : V} {n k : Int} {zs : Fin (pack d).arity → V}
    (hd : 0 < d) (b : Band d n k) (boxed : Has inv (existential d) heap v (box d n))
    (h : heap v = .block (pack d) zs) (i) :
    Has inv (existential d) heap (zs i) (.int k) := by
  have f := boxed.observe
  rw [h] at f
  cases f with
  | block a j guard fields =>
    have eq := ((band_iff hd).mp guard).symm.trans ((band_iff hd).mp b)
    rw [← eq]
    exact fields i

end InvarGenT.Native.Division
