import JCA.Arithmetic.Public

namespace JCA.Arithmetic

/-- A supporting line cuts out a one-dimensional proper face. The
    two tight points have different first coordinates and the third
    feasible point lies off the line. This also witnesses full dimension. -/
def Facet (P : Public) (r : Row) :=
  (∀ d z x, 0 < d → P d z x → 0 ≤ r.slack d z x) ∧
  (∃ d z x e u v, 0 < d ∧ 0 < e ∧ P d z x ∧ P e u v ∧
    z*e ≠ u*d ∧ r.slack d z x = 0 ∧ r.slack e u v = 0) ∧
  ∃ d z x, 0 < d ∧ P d z x ∧ 0 < r.slack d z x

def SameLine (r s : Row) :=
  ∀ d z x, 0 < d → (r.slack d z x = 0 ↔ s.slack d z x = 0)

variable {N j : Nat} {rs : List Row} {r q t : Row}

namespace Row

/-- Slope when moving to the left, with positive denominator b. -/
def Below (r q : Row) := r.a * q.b ≤ q.a * r.b

theorem Below.trans (a : r.Below q) (b : q.Below t)
    (hr : 0 < r.b) (hq : 0 < q.b) (ht : 0 < t.b) : r.Below t := by
  apply Int.le_of_mul_le_mul_left _ hq
  have left := Int.mul_le_mul_of_nonneg_left a (Int.le_of_lt ht)
  have right := Int.mul_le_mul_of_nonneg_left b (Int.le_of_lt hr)
  simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm] at left right ⊢
  omega

theorem max_slope (nonempty : ∃ r ∈ rs, r.Hit j) :
    ∃ q ∈ rs, q.Hit j ∧ ∀ r ∈ rs, r.Hit j → r.Below q := by
  induction rs with
  | nil => simp at nonempty
  | cons t rs ih =>
    by_cases rest : ∃ r ∈ rs, r.Hit j
    · obtain ⟨q,mem,hit,best⟩ := ih rest
      by_cases better : t.Hit j ∧ q.Below t
      · refine ⟨t,by simp,better.1,?_⟩
        intro r inRows h
        rcases List.mem_cons.mp inRows with rfl | tail
        · exact Int.le_refl _
        · exact (best _ tail h).trans better.2 h.1 hit.1 better.1.1
      · refine ⟨q,List.mem_cons_of_mem _ mem,hit,?_⟩
        intro r inRows h
        rcases List.mem_cons.mp inRows with rfl | tail
        · exact (Int.le_total _ _).resolve_right (fun ge => better ⟨h,ge⟩)
        · exact best _ tail h
    · obtain ⟨q,mem,hit⟩ := nonempty
      have eq := (List.mem_cons.mp mem).resolve_right (fun h => rest ⟨_,h,hit⟩)
      subst q
      refine ⟨t,by simp,hit,?_⟩
      intro r inRows h
      have := (List.mem_cons.mp inRows).resolve_right (fun m => rest ⟨_,m,h⟩)
      subst r
      exact Int.le_refl _

theorem offset (r : Row) (z x d a b : Int) :
    r.slack d (d*z-b) (d*x+a) =
      d * r.slack 1 z x + (r.b*a - r.a*b) := by
  rw [← Row.scale]
  simp only [slack,Int.mul_one,Int.mul_sub,Int.mul_add]
  omega

theorem neighbor_bound {z x y : Int}
    (tight : r.slack 1 z x = 0) (next : 0 ≤ r.slack 1 (z-1) y) :
    r.a ≤ r.b * (y-x) := by
  simp only [slack,Int.mul_sub,Int.mul_one] at tight next ⊢
  omega

theorem off_line (typing : Typing (Admits rs)) (mem : r ∈ rs) (hit : r.Hit j)
    (point : Admits rs 1 j ((j : Int)*j)) : ∃ d z x, 0 < d ∧ Admits rs d z x ∧ 0 < r.slack d z x := by
  have next := typing.child (by decide) point
  have later := typing.child (by decide) next
  let y := (j : Int)*j-j-j+1
  by_cases pos : 0 < r.slack 1 ((j : Int)-1) y
  · exact ⟨_,_,_,by decide,next,pos⟩
  · refine ⟨_,_,_,by decide,later,?_⟩
    have posb := hit.1
    have tight := hit.2
    have feasible := next _ mem
    simp only [y,slack,Int.mul_sub,Int.mul_add,Int.mul_one] at tight pos feasible ⊢
    omega

end Row

/-- Any direction respecting the active inequalities admits a small
    rational step. No topological interior or compactness lemma is used. -/
private theorem short_step {z x a b : Int} (point : Admits rs 1 z x)
    (direction : ∀ r ∈ rs, r.slack 1 z x = 0 → r.a*b ≤ r.b*a) :
    ∃ d, 0 < d ∧ Admits rs d (d*z-b) (d*x+a) := by
  have bound (xs : List Row) : ∃ d : Int, 0 < d ∧ ∀ r ∈ xs, r.a*b - r.b*a ≤ d := by
    induction xs with
    | nil => exact ⟨1,by decide,by simp⟩
    | cons r xs ih =>
      obtain ⟨d,pos,big⟩ := ih
      refine ⟨d + (r.a*b-r.b*a).natAbs,by omega,?_⟩
      intro t mem
      rcases List.mem_cons.mp mem with rfl | tail
      · omega
      · have := big t tail; omega
  obtain ⟨d,pos,big⟩ := bound rs
  refine ⟨d,pos,?_⟩
  intro r mem
  rw [Row.offset]
  by_cases tight : r.slack 1 z x = 0
  · have := direction r mem tight
    rw [tight,Int.mul_zero]
    omega
  · have := point r mem
    have scaled := Int.mul_le_mul_of_nonneg_left
      (show 1 ≤ r.slack 1 z x by omega) (Int.le_of_lt pos)
    rw [Int.mul_one] at scaled
    have := big r mem
    omega

/-- Choose the steepest leftward slope of the active lower bounds.
    Since the actual child lies to the left, every upper bound allows
    this slope too. A short step then exposes a nontrivial segment. -/
theorem contact_facet (typing : Typing (Admits rs)) (caller : Covers (Admits rs) N) (le : j ≤ N) :
    ∃ q ∈ rs, Facet (Admits rs) q ∧ q.Hit j := by
  have p := typing.contacts caller le
  obtain ⟨q,mem,hit,best⟩ := Row.max_slope (contact_hit typing caller le)
  refine ⟨q,mem,⟨fun _ _ _ _ h => h q mem,?_,Row.off_line typing mem hit p⟩,hit⟩
  have next := typing.child (by decide) p
  have step : ∀ r ∈ rs, r.slack 1 j ((j : Int)*j) = 0 → r.a*q.b ≤ r.b*q.a := by
    intro r mr tight
    by_cases lower : 0 < r.b
    · rw [Int.mul_comm r.b q.a]
      exact best r mr ⟨lower,tight⟩
    · have upper := Row.neighbor_bound tight (next _ mr)
      have chosen := Row.neighbor_bound hit.2 (next _ mem)
      have left := Int.mul_le_mul_of_nonneg_right upper (Int.le_of_lt hit.1)
      have right := Int.mul_le_mul_of_nonpos_left (by omega : r.b ≤ 0) chosen
      rw [Int.mul_assoc] at left
      rw [Int.mul_comm q.b (_-_)] at right
      exact Int.le_trans left right
  obtain ⟨d,pos,inRows⟩ := short_step p step
  refine ⟨_,_,_,_,_,_,by decide,pos,p,inRows,?_,hit.2,?_⟩
  · have := hit.1
    rw [Int.mul_one,Int.mul_comm]
    omega
  · rw [Row.offset,hit.2,Int.mul_zero,Int.mul_comm q.b q.a]
    omega

private theorem representatives (P : Public) (rs : List Row) :
    ∃ qs : List Row, qs.Pairwise (fun r s => ¬ SameLine r s) ∧
      (∀ q ∈ qs, q ∈ rs ∧ Facet P q ∧ 0 < q.b) ∧
      ∀ r ∈ rs, Facet P r → 0 < r.b → ∃ q ∈ qs, SameLine r q := by
  induction rs with
  | nil => exact ⟨[],by simp,by simp,by simp⟩
  | cons r rs ih =>
    obtain ⟨qs,nd,ok,cover⟩ := ih
    by_cases add : Facet P r ∧ 0 < r.b ∧ ¬ ∃ q ∈ qs, SameLine r q
    · refine ⟨r::qs,List.pairwise_cons.mpr ⟨?_,nd⟩,?_,?_⟩
      · exact fun q mem same => add.2.2 ⟨q,mem,same⟩
      · intro q mem
        rcases List.mem_cons.mp mem with rfl | tail
        · exact ⟨by simp,add.1,add.2.1⟩
        · exact ⟨List.mem_cons_of_mem _ (ok q tail).1,(ok q tail).2⟩
      · intro t mem facet pos
        rcases List.mem_cons.mp mem with rfl | tail
        · exact ⟨_,by simp,fun _ _ _ _ => Iff.rfl⟩
        · obtain ⟨q,h,same⟩ := cover t tail facet pos
          exact ⟨q,List.mem_cons_of_mem _ h,same⟩
    · refine ⟨qs,nd,?_,?_⟩
      · exact fun q mem => ⟨List.mem_cons_of_mem _ (ok q mem).1,(ok q mem).2⟩
      · intro t mem facet pos
        rcases List.mem_cons.mp mem with rfl | tail
        · exact Classical.byContradiction fun h => add ⟨facet,pos,h⟩
        · exact cover t tail facet pos

/-- The bound counts distinct geometric facets, even when the input
    repeats a row, rescales it, or adds redundant supporting lines. -/
theorem public_facets (typing : Typing (Admits rs)) (caller : Covers (Admits rs) N) :
    ∃ qs : List Row, (N+2)/2 ≤ qs.length ∧ qs.Pairwise (fun r s => ¬ SameLine r s) ∧
      ∀ q ∈ qs, q ∈ rs ∧ Facet (Admits rs) q ∧ 0 < q.b := by
  obtain ⟨qs,nd,ok,cover⟩ := representatives (Admits rs) rs
  refine ⟨qs,?_,nd,ok⟩
  have hits : ∀ j ∈ List.range (N+1), ∃ q ∈ qs, q.Hit j := by
    intro j mem
    obtain ⟨r,inRows,facet,hit⟩ := contact_facet typing caller
      (Nat.le_of_lt_succ (List.mem_range.mp mem))
    obtain ⟨q,mq,same⟩ := cover r inRows facet hit.1
    exact ⟨q,mq,(ok q mq).2.2,(same _ _ _ (by decide)).mp hit.2⟩
  have bound := count_contacts qs List.nodup_range hits
  rw [List.length_range] at bound
  omega

end JCA.Arithmetic
