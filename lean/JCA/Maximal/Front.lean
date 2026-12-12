import JCA.Maximal.Order

namespace JCA.Maximal
variable {S T : Type} {rank : S → Nat} {n : Nat}

def Incomparable (R T : Public rank n) := ¬ Above R T ∧ ¬ Above T R

/-- One representative per maximal relation in a finite pool. -/
structure Front (view : T → Public rank n) (pool result : List T) : Prop where
  from_pool : ∀ p ∈ result, p ∈ pool
  dominates : ∀ p ∈ pool, ∃ q ∈ result, Above (view q) (view p)
  antichain : result.Pairwise fun p q => Incomparable (view p) (view q)

variable (test : T → T → Bool)

def insert (p : T) (rest : List T) :=
  if rest.any (fun q => test q p) then rest
  else p :: rest.filter (fun q => !test p q)

def frontier (pool : List T) : List T := pool.foldr (insert test) []

variable {view : T → Public rank n}
  (correct : ∀ p q, test p q = true ↔ Above (view p) (view q))
  {pool result : List T}

include correct in
theorem insert_front (p : T) (ok : Front view pool result) :
    Front view (p :: pool) (insert test p result) := by
  rw [insert]
  split
  · rename_i old
    obtain ⟨q,m,h⟩ := List.any_eq_true.mp old
    refine ⟨fun x hx => .tail _ (ok.from_pool x hx),?_,ok.antichain⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | mem
    · exact ⟨q,m,(correct ..).mp h⟩
    · exact ok.dominates _ mem
  · rename_i novel
    refine ⟨?_,?_,?_⟩
    · intro q mem
      rcases List.mem_cons.mp mem with rfl | h
      · exact .head _
      · exact .tail _ (ok.from_pool q (List.mem_filter.mp h).1)
    · intro q mem
      rcases List.mem_cons.mp mem with rfl | h
      · exact ⟨_,.head _,.refl _⟩
      obtain ⟨r,m,higher⟩ := ok.dominates q h
      by_cases dropped : test p r
      · exact ⟨p,.head _,((correct ..).mp dropped).trans higher⟩
      · exact ⟨r,.tail _ (List.mem_filter.mpr ⟨m,by simp [dropped]⟩),higher⟩
    · apply List.pairwise_cons.mpr
      refine ⟨?_,ok.antichain.filter _⟩
      intro q mem
      obtain ⟨m,h⟩ := List.mem_filter.mp mem
      exact ⟨fun inc => by rw [(correct p q).mpr inc] at h; contradiction,
        fun inc => novel (List.any_eq_true.mpr ⟨q,m,(correct ..).mpr inc⟩)⟩

include correct in
theorem frontier_spec (pool : List T) : Front view pool (frontier test pool) := by
  induction pool with
  | nil => exact ⟨by simp [frontier],by simp,by simp [frontier]⟩
  | cons p pool ih => exact insert_front test correct p ih

theorem Front.unique (ok : Front view pool result) {p q} (hp : p ∈ result)
    (hq : q ∈ result) (above : Above (view p) (view q)) : p = q := by
  have a := ok.antichain
  clear ok
  induction result with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨h,t⟩ := List.pairwise_cons.mp a
    rcases List.mem_cons.mp hp with rfl | mp <;> rcases List.mem_cons.mp hq with rfl | mq
    · rfl
    · exact ((h _ mq).1 above).elim
    · exact ((h _ mp).2 above).elim
    · exact ih mp mq t

theorem Front.maximal (ok : Front view pool result) {p q} (hp : p ∈ result)
    (hq : q ∈ pool) (larger : Above (view q) (view p)) : Above (view p) (view q) := by
  obtain ⟨r,hr,h⟩ := ok.dominates q hq
  rw [← ok.unique hr hp (h.trans larger)]
  exact h

end JCA.Maximal
