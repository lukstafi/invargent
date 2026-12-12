import InvarGenT.Native.Division
import InvarGenT.Native.Double

namespace InvarGenT.Native.Midpoint
open Division
variable {w : Nat} {lo hi n : Int}

/-- Inclusive endpoints of a nonempty search window. -/
structure Window (w : Nat) (lo hi : Int) : Prop where
  lower : 0 ≤ lo
  order : lo ≤ hi
  upper : hi < 2^w

def ideal (lo hi : Int) := (hi + lo) / 2

def simple (w : Nat) (lo hi : Int) := word w (wrap w (hi + lo)) 2

def offset (w : Nat) (lo hi : Int) :=
  wrap w (lo + word w (wrap w (hi + wrap w ((-1) * lo))) 2)

theorem inside (a : Window w lo hi) : lo ≤ ideal lo hi ∧ ideal lo hi ≤ hi := by
  obtain ⟨_,_,_⟩ := a
  unfold ideal
  omega

theorem simple_ok (d : Fits w 2) (h : Fits w (hi+lo)) : simple w lo hi = ideal lo hi := by
  rw [simple,wrap_iff.mpr h,word_eq (by decide) d h,floor_eq (by decide),ideal]

theorem offset_bounds (a : Window w lo hi) :
    Fits w ((-1)*lo) ∧ Fits w (hi + (-1)*lo) ∧ Fits w (lo + (hi + (-1)*lo)/2) := by
  obtain ⟨_,_,_⟩ := a
  simp only [Fits,Int.neg_mul,Int.one_mul]
  omega

theorem offset_ok (d : Fits w 2) (a : Window w lo hi) :
    offset w lo hi = ideal lo hi := by
  obtain ⟨l,m,r⟩ := offset_bounds a
  rw [offset,wrap_iff.mpr l,wrap_iff.mpr m,word_eq (by decide) d m,
    floor_eq (by decide),wrap_iff.mpr r,ideal]
  omega

theorem simple_bad (d : Fits w 2) (a : Window w lo hi) (bad : ¬ Fits w (hi+lo)) :
    simple w lo hi < 0 := by
  obtain ⟨_,_,_⟩ := a
  unfold Fits at bad
  have eq : wrap w (hi+lo) = hi+lo - 2^(w+1) := by
    have eq := wrap_period w (hi+lo - 2^(w+1))
    rw [Int.sub_add_cancel] at eq
    rw [eq]
    apply wrap_iff.mpr
    rw [Fits, Int.pow_succ]
    omega
  rw [simple,word_eq (by decide) d (wrap_fits ..),floor_eq (by decide),eq,Int.pow_succ]
  omega

theorem simple_iff (d : Fits w 2) (a : Window w lo hi) :
    lo ≤ simple w lo hi ∧ simple w lo hi ≤ hi ↔ Fits w (hi+lo) := by
  constructor
  · rintro ⟨l,_⟩
    exact Classical.byContradiction fun bad =>
      by have := a.lower; have := simple_bad d a bad; omega
  · intro h
    rw [simple_ok d h]
    exact inside a

/-- The exact length threshold when using the direct sum, assuming
    lengths themselves fit in a signed word. -/
theorem threshold (d : Fits (w+1) 2) (rep : Fits (w+1) n) :
    (∀ lo hi, 0 ≤ lo → lo ≤ hi → hi < n →
      lo ≤ simple (w+1) lo hi ∧ simple (w+1) lo hi ≤ hi) ↔ n ≤ 2^w := by
  have p : (0 : Int) < 2^w := Int.pow_pos (by decide)
  constructor
  · intro safe
    apply Classical.byContradiction
    intro bad
    have a : Window (w+1) (n-1) (n-1) := ⟨by omega,by omega,by unfold Fits at rep; omega⟩
    have e := (simple_iff d a).mp (safe _ _ a.lower a.order (by omega))
    rw [Fits,Int.pow_succ] at e
    omega
  · intro small lo hi left order right
    apply (simple_iff d ⟨left,order,Int.lt_trans right rep.2⟩).mpr
    rw [Fits,Int.pow_succ]
    omega

end InvarGenT.Native.Midpoint

namespace InvarGenT.Native.Midpoint
open Division

/-- The two recursive branches of bsearch2_harder4 abstract the
    comparison with the key. Only an in-bounds access can continue. -/
inductive Reach (w : Nat) (n : Int) (mid : Int → Int → Int) : Int → Int → Prop where
  | initial : Reach w n mid 0 (wrap w (n-1))
  | left {lo hi} : Reach w n mid lo hi → lo ≤ hi →
      0 ≤ mid lo hi → mid lo hi < n →
      Reach w n mid lo (wrap w (mid lo hi-1))
  | right {lo hi} : Reach w n mid lo hi → lo ≤ hi →
      0 ≤ mid lo hi → mid lo hi < n →
      Reach w n mid (wrap w (mid lo hi+1)) hi

variable {w : Nat} {lo hi n : Int} {mid : Int → Int → Int}

def Safe (w : Nat) (n : Int) (mid : Int → Int → Int) :=
  ∀ lo hi, Reach w n mid lo hi → lo ≤ hi → 0 ≤ mid lo hi ∧ mid lo hi < n

theorem updates (rep : Fits w n) {k : Int} (l : 0 ≤ k) (r : k < n) :
    Fits w (k-1) ∧ Fits w (k+1) := by
  have p : (0 : Int) < 2^w := Int.pow_pos (by decide)
  unfold Fits at *
  omega

theorem Reach.bounds (rep : Fits w n) (len : 0 ≤ n) (path : Reach w n mid lo hi) :
    0 ≤ lo ∧ lo ≤ n ∧ -1 ≤ hi ∧ hi < n := by
  induction path with
  | initial =>
    have p : (0 : Int) < 2^w := Int.pow_pos (by decide)
    rw [wrap_iff.mpr (show Fits w (n-1) by unfold Fits at *; omega)]
    omega
  | left _ _ l r ih =>
    rw [wrap_iff.mpr (updates rep l r).1]
    omega
  | right _ _ l r ih =>
    rw [wrap_iff.mpr (updates rep l r).2]
    omega

theorem safe_of_windows (rep : Fits w n) (len : 0 ≤ n)
    (ok : ∀ lo hi, 0 ≤ lo → lo ≤ hi → hi < n → lo ≤ mid lo hi ∧ mid lo hi ≤ hi) :
    Safe w n mid := by
  intro lo hi path go
  obtain ⟨l,_,_,r⟩ := path.bounds rep len
  have := ok lo hi l go r
  omega

theorem offset_safe (d : Fits w 2) (rep : Fits w n) (len : 0 ≤ n) :
    Safe w n (offset w) := by
  apply safe_of_windows rep len
  intro lo hi l h r
  have a : Window w lo hi := ⟨l,h,Int.lt_trans r rep.2⟩
  rw [offset_ok d a]
  exact inside a

/-- Above the threshold, following the right branch either reaches
    overflow now or strictly reduces the distance to the last index.
    A key greater than every element motivates this branch sequence. -/
private theorem walk (d : Fits (w+1) 2) (rep : Fits (w+1) n) (large : 2^w < n)
    (path : Reach (w+1) n (simple (w+1)) lo (n-1)) (active : lo ≤ n-1)
    (fuel : Nat) (enough : n-lo ≤ fuel) :
    ∃ i, Reach (w+1) n (simple (w+1)) i (n-1) ∧ i ≤ n-1 ∧ simple (w+1) i (n-1) < 0 := by
  have p : (0 : Int) < 2^w := Int.pow_pos (by decide)
  induction fuel generalizing lo with
  | zero => omega
  | succ fuel ih =>
    have l := (path.bounds rep (by omega)).1
    have a : Window (w+1) lo (n-1) := ⟨l,active,by unfold Fits at rep; omega⟩
    by_cases fit : Fits (w+1) (n-1 + lo)
    · have eq := simple_ok d fit
      have next : lo ≤ simple (w+1) lo (n-1) ∧ simple (w+1) lo (n-1) < n-1 := by
        rw [eq,ideal]
        rw [Fits,Int.pow_succ] at fit
        omega
      have lower : 0 ≤ simple (w+1) lo (n-1) := by omega
      have upper : simple (w+1) lo (n-1) < n := by omega
      have step := Reach.right path active lower upper
      rw [wrap_iff.mpr (updates rep lower upper).2] at step
      exact ih step (by omega) (by omega)
    · exact ⟨lo,path,active,simple_bad d a fit⟩

theorem search_iff (d : Fits (w+1) 2) (rep : Fits (w+1) n) (len : 0 ≤ n) :
    Safe (w+1) n (simple (w+1)) ↔ n ≤ 2^w := by
  constructor
  · intro ok
    apply Int.le_of_not_gt
    intro large
    have p : (0 : Int) < 2^w := Int.pow_pos (by decide)
    have start : Reach (w+1) n (simple (w+1)) 0 (wrap (w+1) (n-1)) := .initial
    rw [wrap_iff.mpr (show Fits (w+1) (n-1) by unfold Fits at *; omega)] at start
    obtain ⟨i,path,active,bad⟩ := walk d rep large start (by omega) n.toNat (by omega)
    have := ok _ _ path active
    omega
  · exact fun small => safe_of_windows rep len ((threshold d rep).mpr small)

end InvarGenT.Native.Midpoint
