import JCA.Arithmetic.Facets

namespace JCA.Arithmetic

variable {rs : List Row} {r q t : Row} {N : Nat}

def Row.IsCap (r : Row) := r.a < 0 ∧ r.b = 0

/-- The orbit continues past zero. An upper bound on x would fail
    at a sufficiently negative z because the orbit is quadratic. -/
theorem nonnegative_x (typing : Typing (Admits rs)) (origin : Admits rs 1 0 0)
    (mem : r ∈ rs) : 0 ≤ r.b := by
  apply Int.le_of_not_gt
  intro neg
  let n := r.a.natAbs + r.c.natAbs + 1
  have inside := typing.reach (by decide) origin n r mem
  simp only [Row.slack,advance,Int.mul_one,Int.mul_zero,Int.sub_zero,
    Int.zero_sub,Int.mul_neg,Int.zero_add] at inside
  have hn : 0 < (n : Int) := by unfold n; omega
  have nonneg := Int.le_of_lt hn
  have quadratic := Int.mul_le_mul_of_nonneg_right (show r.b ≤ -1 by omega)
    (Int.mul_nonneg nonneg nonneg)
  rw [Int.neg_mul,Int.one_mul] at quadratic
  have linear := Int.mul_le_mul_of_nonneg_right (show -r.a+r.c.natAbs+1 ≤ (n : Int) by
    unfold n; omega) nonneg
  rw [Int.add_mul,Int.add_mul,Int.neg_mul,Int.one_mul] at linear
  have constant := Int.mul_le_mul_of_nonneg_left (show 1 ≤ (n : Int) by omega)
    (show 0 ≤ (r.c.natAbs : Int) by omega)
  rw [Int.mul_one] at constant
  omega

private theorem slope_bound (rs : List Row) : ∃ m : Nat, ∀ r ∈ rs, -r.a ≤ (m : Int) := by
  induction rs with
  | nil => exact ⟨0,by simp⟩
  | cons r rs ih =>
    obtain ⟨m,big⟩ := ih
    refine ⟨m + r.a.natAbs,?_⟩
    intro q mem
    rcases List.mem_cons.mp mem with rfl | tail
    · omega
    · have := big q tail; omega

/-- A single ray from the origin satisfies all the non-cap rows. -/
private theorem ray (typing : Typing (Admits rs)) (origin : Admits rs 1 0 0)
    {m : Nat} (bound : ∀ r ∈ rs, -r.a ≤ (m : Int)) (mem : r ∈ rs) (free : ¬r.IsCap)
    {d z : Int} (pos : 0 < d) (right : 0 ≤ z) : 0 ≤ r.slack d z (m*z) := by
  have b := nonnegative_x typing origin mem
  have a := bound r mem
  have slope : 0 ≤ r.a + r.b * m := by
    by_cases zero : r.b = 0
    · have h : ¬ r.a < 0 := fun neg => free ⟨neg,zero⟩
      rw [zero,Int.zero_mul]; omega
    · have h := Int.mul_le_mul_of_nonneg_right (show 1 ≤ r.b by omega)
        (show 0 ≤ (m : Int) by omega)
      rw [Int.one_mul] at h
      omega
  have c : 0 ≤ r.c := by simpa [Row.slack] using origin r mem
  have delta := Int.mul_nonneg slope right
  rw [Int.add_mul,Int.mul_assoc] at delta
  exact Int.add_nonneg delta (Int.mul_nonneg c (Int.le_of_lt pos))

theorem cap_required (typing : Typing (Admits rs)) (origin : Admits rs 1 0 0) :
    ∃ r ∈ rs, r.IsCap := by
  apply Classical.byContradiction
  intro none
  obtain ⟨m,bound⟩ := slope_bound rs
  have inside : Admits rs 1 (m+1 : Nat) ((m : Int)*(m+1 : Nat)) :=
    fun r mem => ray typing origin bound mem (fun cap => none ⟨r,mem,cap⟩)
      (by decide) (by omega)
  have fail := typing.safe (by decide) inside (m+1)
  simp only [advance,Int.natCast_add,Int.natCast_one,Int.mul_one,Int.mul_add,Int.add_mul,
    Int.one_mul] at fail
  omega

def Row.Tighter (r q : Row) := r.c * (-q.a) ≤ q.c * (-r.a)

theorem Row.Tighter.trans (h : r.Tighter q) (g : q.Tighter t)
    (hr : r.IsCap) (hq : q.IsCap) (ht : t.IsCap) : r.Tighter t := by
  apply Int.le_of_mul_le_mul_left _ (show 0 < -q.a by have := hq.1; omega)
  have left := Int.mul_le_mul_of_nonneg_left h (show 0 ≤ -t.a by have := ht.1; omega)
  have right := Int.mul_le_mul_of_nonneg_left g (show 0 ≤ -r.a by have := hr.1; omega)
  simp only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] at left right ⊢
  omega

private theorem tightest (nonempty : ∃ q ∈ rs, q.IsCap) :
    ∃ q ∈ rs, q.IsCap ∧ ∀ r ∈ rs, r.IsCap → q.Tighter r := by
  induction rs with
  | nil => simp at nonempty
  | cons t rs ih =>
    by_cases rest : ∃ r ∈ rs, r.IsCap
    · obtain ⟨q,mem,cap,best⟩ := ih rest
      by_cases smaller : t.IsCap ∧ t.Tighter q
      · refine ⟨t,by simp,smaller.1,?_⟩
        intro r mr hr
        rcases List.mem_cons.mp mr with rfl | member
        · exact Int.le_refl _
        · exact smaller.2.trans (best r member hr) smaller.1 cap hr
      · refine ⟨q,List.mem_cons_of_mem _ mem,cap,?_⟩
        intro r mr hr
        rcases List.mem_cons.mp mr with rfl | member
        · exact (Int.le_total _ _).resolve_right (fun lt => smaller ⟨hr,lt⟩)
        · exact best r member hr
    · obtain ⟨q,mq,hq⟩ := nonempty
      have := (List.mem_cons.mp mq).resolve_right (fun h => rest ⟨_,h,hq⟩)
      subst q
      refine ⟨t,by simp,hq,?_⟩
      intro r mr hr
      have := (List.mem_cons.mp mr).resolve_right (fun h => rest ⟨_,h,hr⟩)
      subst r
      exact Int.le_refl _

theorem vertical_facet (typing : Typing (Admits rs)) (origin : Admits rs 1 0 0) :
    ∃ q ∈ rs, Facet (Admits rs) q ∧ q.IsCap := by
  obtain ⟨q,mem,cap,best⟩ := tightest (cap_required typing origin)
  obtain ⟨m,bound⟩ := slope_bound rs
  have pos : 0 < -q.a := by have := cap.1; omega
  have right : 0 ≤ q.c := by simpa [Row.slack] using origin q mem
  have inside : Admits rs (-q.a) q.c (m*q.c) := by
    intro r mr
    by_cases h : r.IsCap
    · have cmp := best r mr h
      unfold Row.Tighter at cmp
      rw [Int.mul_neg,Int.mul_comm q.c] at cmp
      rw [Row.slack,h.2,Int.zero_mul]
      omega
    · exact ray typing origin bound mr h pos right
  have up : Admits rs (-q.a) q.c (m*q.c+1) := by
    intro r mr
    have atRay := inside r mr
    have inc := nonnegative_x typing origin mr
    rw [Row.slack,Int.mul_add,Int.mul_one]
    unfold Row.slack at atRay
    omega
  have tight (x : Int) : q.slack (-q.a) q.c x = 0 := by
    rw [Row.slack,cap.2,Int.zero_mul,Int.mul_neg,Int.mul_comm q.c]
    omega
  refine ⟨q,mem,⟨fun _ _ _ _ h => h q mem,?_,?_⟩,cap⟩
  · refine ⟨_,_,_,_,_,_,pos,pos,inside,up,Or.inr ?_,tight _,tight _⟩
    rw [Int.add_mul,Int.one_mul]
    omega
  · refine ⟨_,_,_,by decide,typing.child (by decide) origin,?_⟩
    simp only [Row.slack,cap.2,Int.zero_mul,Int.mul_sub,Int.mul_zero,Int.mul_one]
    omega

theorem cap_distinct (cap : q.IsCap) (lower : 0 < r.b) : ¬ SameLine q r := by
  intro same
  have pos : 0 < -q.a := by have := cap.1; omega
  have both (x : Int) : r.slack (-q.a) q.c x = 0 := by
    apply (same _ _ _ pos).mp
    rw [Row.slack,cap.2,Int.zero_mul,Int.mul_neg,Int.mul_comm q.c]
    omega
  have a := both 0
  have b := both 1
  simp only [Row.slack,Int.mul_one,Int.mul_zero] at a b
  omega

/-- The N+1 lower facets and the vertical cap have pairwise distinct
    supporting lines. The typing may omit other safe callers. -/
theorem all_facets (typing : Typing (Admits rs)) (caller : Covers (Admits rs) N) :
    ∃ qs : List Row, qs.length = N+2 ∧ qs.Pairwise (fun r s => ¬ SameLine r s) ∧
      ∀ q ∈ qs, q ∈ rs ∧ Facet (Admits rs) q := by
  have origin : Admits rs 1 0 0 := by
    simpa using typing.contacts caller (Nat.zero_le N)
  obtain ⟨q,mq,face,cap⟩ := vertical_facet typing origin
  obtain ⟨qs,size,nd,ok⟩ := public_facets typing caller
  refine ⟨q::qs,by rw [List.length_cons,← size],List.pairwise_cons.mpr ⟨?_,nd⟩,?_⟩
  · exact fun r mr => cap_distinct cap (ok r mr).2.2
  · intro r mr
    rcases List.mem_cons.mp mr with rfl | tail
    · exact ⟨mq,face⟩
    · exact ⟨(ok _ tail).1,(ok _ tail).2.1⟩

private theorem count_lines (qs : List Row) (nd : qs.Pairwise (fun r s => ¬ SameLine r s))
    (inside : ∀ q ∈ qs, q ∈ rs) : qs.length ≤ rs.length := by
  induction qs generalizing rs with
  | nil => simp
  | cons q qs ih =>
    obtain ⟨fresh,tail⟩ := List.pairwise_cons.mp nd
    have mem := inside q (by simp)
    have bound : qs.length ≤ (rs.erase q).length := by
      apply ih tail
      intro r mr
      have ne : r ≠ q := by
        rintro rfl
        exact fresh r mr (fun _ _ _ _ => Iff.rfl)
      rw [List.mem_erase_of_ne ne]
      exact inside r (List.mem_cons_of_mem _ mr)
    have := List.length_pos_of_mem mem
    rw [List.length_erase_of_mem mem] at bound
    rw [List.length_cons]
    omega

theorem sharp_lower (typing : Typing (Admits rs)) (caller : Covers (Admits rs) N) :
    N+2 ≤ rs.length := by
  obtain ⟨qs,size,nd,ok⟩ := all_facets typing caller
  rw [← size]
  exact count_lines qs nd (fun q mq => (ok q mq).1)

theorem optimum (N : Nat) :
    Typing (Admits (publicRows N)) ∧ Covers (Admits (publicRows N)) N ∧
    (publicRows N).length = N+2 ∧
    ∀ rs, Typing (Admits rs) → Covers (Admits rs) N → (publicRows N).length ≤ rs.length := by
  rw [public_exact,public_size]
  exact ⟨capped_typing _,capped_covers _,rfl,fun _ h c => sharp_lower h c⟩

theorem sharp_1024 (typing : Typing (Admits rs)) (caller : Covers (Admits rs) 1024) :
    1026 ≤ rs.length := sharp_lower typing caller

end JCA.Arithmetic
