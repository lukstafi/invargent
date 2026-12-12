import JCA.LocalSlots.Dictionary

namespace JCA.LocalSlots
open Programs Pattern Branching

variable {S H X : Type} {r : S → Nat} {n m l : Nat}

attribute [local instance] Decision.termEq

theorem support [DecidableEq S] (P : Program r X)
    [∀ i, DecidableEq (P.β i)] [∀ i, DecidableEq (P.γ i)]
    {xs} (h : applicable P xs = true) (i : Profile r) :
    i ∈ xs.map Prod.fst ↔ i ∈ stream P := by
  have rel := (fits_iff ..).mp h i
  unfold stream
  constructor
  · intro m
    apply Classical.byContradiction
    intro notIn
    exact (missing ..).mp (Nat.eq_zero_of_le_zero
      (Nat.le_trans rel.1 (Nat.le_of_eq ((missing ..).mpr notIn)))) m
  · intro m
    apply Classical.byContradiction
    intro notIn
    exact (missing ..).mp (rel.2 ((missing ..).mpr notIn)) m

namespace Pins

variable (A : Pins r n)

theorem goal_inj (diff : A.Distinct) {i j : Fin n} (h : A.goal i = A.goal j) : i = j := by
  have eq : lift (A.target i) = (lift (A.target j) : Pattern r Nat) :=
    congrArg Prod.fst (congrArg Prod.snd h)
  exact diff i j (by simpa using congrArg (eval (fun _ => A.atom)) eq)

theorem other (j : Fin n) : A.goal j ≠ A.donor := by
  intro e
  have h : (hole 0 : Pattern r Nat) = lift A.atom :=
    congrArg Prod.fst (congrArg Prod.fst e)
  cases h

theorem identifies (diff : A.Distinct) (f : Mask n) (i : Fin n) :
    A.goal i ∈ A.word n (yes f) ↔ f i = true := by
  have no : A.goal i ∉ List.replicate n A.donor :=
    fun h => A.other i (List.mem_replicate.mp h).2
  rw [word,List.mem_append,or_iff_right no,List.mem_map]
  constructor
  · rintro ⟨j,m,e⟩
    cases A.goal_inj diff e
    exact (List.mem_filter.mp m).2
  · exact fun h => ⟨i,List.mem_filter.mpr ⟨(indices n).complete _,h⟩,rfl⟩

variable [DecidableEq S] (table : List (Packet r)) {d : Nat}
    (ok : Linear.Recognizes (Machine.reader table) d) (syms : Roster S)
    (pos : 0 < d) (depth : ∀ j, (A.target j).depth ≤ d)
include ok syms pos depth

theorem admitted (diff : A.Distinct) (f : Mask n) :
    ∃ xs ∈ table, ∀ i, A.goal i ∈ xs.map Prod.fst ↔ f i = true := by
  let B := A.select (yes f)
  let P := B.program n
  have accept : (Machine.reader table).run (A.word n (yes f)) = true := by
    rw [A.runs n _ _ ok syms pos depth diff]
    have h := Thesis.Tuples.length_bound (Fixed.dedup_unique (yes f))
      (fun _ _ => (indices n).complete _)
    simpa only [indices,List.length_ofFn] using h
  rw [← A.letters] at accept
  have hit : Machine.run table P = true := by
    rw [Machine.run,(clear_iff P).mpr (B.clear n),Bool.true_and]
    simp only [Reader.run,Reader.scan,stream,List.foldr_map] at accept
    exact accept
  obtain ⟨_,xs,m,h⟩ := (present P).mp ((Machine.agrees table P).mp hit)
  exact ⟨xs,m,fun i => (support P h _).trans (by
    rw [A.letters]; exact A.identifies diff f i)⟩

/-- Even a table optimized by discarding redundant certificates has
    to retain exponentially many different supports. -/
theorem table_lower (diff : A.Distinct) : 2^n ≤ table.length := by
  classical
  let payload f := (A.admitted table ok syms pos depth diff f).choose
  have inj (f g) (e : payload f = payload g) : f = g := by
    funext j
    have same (x) : A.goal j ∈ (payload x).map Prod.fst ↔ x j = true :=
      (A.admitted table ok syms pos depth diff x).choose_spec.2 j
    exact Bool.eq_iff_iff.mpr (by rw [← same,← same,e])
  have nd : ((masks n).map payload).Nodup := List.pairwise_map.mpr
    (List.Pairwise.imp (fun ne e => ne (inj _ _ e)) (distinct_masks n))
  have h := Thesis.Tuples.length_bound (ys := table) nd (by
    intro _ m
    obtain ⟨f,_,rfl⟩ := List.mem_map.mp m
    exact (A.admitted table ok syms pos depth diff f).choose_spec.1)
  simpa only [List.length_map,many_masks] using h

end Pins

theorem Colours.table_lower {b : Nat} (h : 0 < b) (p d : Nat)
    (table : List (Packet (rank b p))) (ok : Linear.Recognizes (Machine.reader table) (d+2)) :
    2^(b^(p^(d+1))) ≤ table.length :=
  (pins h p d).table_lower table ok (alphabet b) (Nat.zero_lt_succ _)
    (fun j => depth h j) (distinct h p d)

end JCA.LocalSlots
