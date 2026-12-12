import JCA.Designated.Seeds
import JCA.Designated.Candidate

namespace JCA.Designated.Seed
open Pattern Certificate

variable {S X : Type} {rank : S → Nat} {n m : Nat}

theorem residuals {E : Constraint rank X} {ps} (run : Run E ps)
    {t} (sat : Holds E t) (xs : List X) (cover : Covers E xs) :
    ∃ ys : List X, ps.length + ys.length ≤ xs.length ∧
      ∀ x ∈ xs, ∀ y, occurs y (compose ps x) → y ∈ ys := by
  classical
  induction run generalizing xs with
  | done =>
    exact ⟨xs,by simp,fun x m y o => (show y = x from o).symm ▸ m⟩
  | @step E a ps found _ ih =>
    let zs := xs.filter (fun x => decide (x ≠ a.var))
    have spec (y) : y ∈ zs ↔ y ∈ xs ∧ y ≠ a.var := by simp [zs]
    obtain ⟨_,_,small,sub⟩ := Pivot.reduces found cover sat
    have kept (x) (m : x ∈ xs) (y) (o : occurs y (a.bind x)) : y ∈ zs := by
      apply (spec y).mpr
      unfold Pivot.bind at o
      split at o
      · obtain ⟨e,mem,w⟩ := found
        exact ⟨cover _ mem _ (Walk.origin w _ (.inr o)),
          fun eq => Walk.absent w (sat _ mem) (eq ▸ o)⟩
      · rename_i ne
        cases (show y = x from o)
        exact ⟨m,ne⟩
    obtain ⟨ys,l,h⟩ := ih (Pivot.next found sat) zs
      (fun e m x o => (spec x).mpr (sub x (small e m x o)))
    refine ⟨ys,?_,?_⟩
    · have shorter : zs.length < xs.length := by
        apply Nat.lt_of_not_ge
        intro bound
        have eq : zs = xs := List.filter_sublist.eq_of_length_le bound
        obtain ⟨e,mem,w⟩ := found
        have hit := cover _ mem a.var (Walk.origin w _ (.inl rfl))
        exact ((spec _).mp (eq.symm ▸ hit)).2 rfl
      rw [List.length_cons]
      omega
    · intro x m y o
      obtain ⟨z,a,b⟩ := (occurs_sub ..).mp o
      exact h _ (kept x m z a) _ b

theorem free_cost {E : Constraint rank X} {ps} (run : Run E ps)
    {t} (sat : Holds E t) (xs : List X) (cover : Covers E xs)
    (free : List X) (nd : free.Nodup) (inside : free ⊆ xs) {G : X → Pattern rank X}
    (win : Unifies E G) (copies : ∀ x ∈ free, G x = hole x) :
    ps.length + free.length ≤ xs.length := by
  classical
  obtain ⟨ys,bound,res⟩ := residuals run sat xs cover
  have named (x) (m : x ∈ free) : ∃ y ∈ ys, G y = hole x := by
    have h := (run.factors win x).trans (copies x m)
    cases e : compose ps x with
    | node => rw [e,sub] at h; contradiction
    | hole y =>
      rw [e,sub] at h
      exact ⟨y,res x (inside m) y (by rw [e]; rfl),h⟩
  have lower : free.length ≤ ys.length := by
    let ts := ys.map G
    have place : (free.map (hole (rank := rank))) ⊆ ts := by
      intro p m
      obtain ⟨x,mx,rfl⟩ := List.mem_map.mp m
      exact List.mem_map.mpr (named x mx)
    have uniq : (free.map (hole (rank := rank))).Nodup :=
      List.pairwise_map.mpr (nd.imp (fun h e => h (hole.inj e)))
    simpa [ts] using Decision.minimal uniq (fun _ m => place m)
  omega

variable (U T : Mask n) [DecidablePred U] [DecidablePred T]

def inputs := (names n).filter fun i => decide (retained U T i)

def budget := n - (inputs U T).length

theorem distinct (k) : (names k).Nodup := by
  unfold names
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt
  rw [List.getElem_ofFn,List.getElem_ofFn]
  exact fun eq => Nat.ne_of_lt lt (congrArg Fin.val eq)

/-- Every private name and every retained universal needs its own
    unbound representative. Thus a pivot trace has at most one step
    per remaining public coordinate. -/
theorem pivot_bound (A : Alphabet rank) {E : Matrix rank n (Fin m)} {ps}
    (run : Run E ps) {R} (v : Leading U T R E) : ps.length ≤ budget U T := by
  let free : List (Var n (Fin m)) :=
    (inputs U T).map Sum.inl ++ (names m).map Sum.inr
  have nd : free.Nodup := by
    rw [List.Nodup,List.pairwise_append]
    refine ⟨List.pairwise_map.mpr ?_,List.pairwise_map.mpr ?_,?_⟩
    · exact ((distinct n).filter _).imp (fun h e => h (Sum.inl.inj e))
    · exact (distinct m).imp (fun h e => h (Sum.inr.inj e))
    · intro x h y k
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp k
      exact fun e => by cases e
  obtain ⟨w,G,_,scope,win⟩ := (leading_generic U T R E A).mp v
  have copies (x) (m : x ∈ free) : values T w G x = hole x := by
    rcases List.mem_append.mp m with h | h
    · obtain ⟨i,mi,rfl⟩ := List.mem_map.mp h
      have keep : retained U T i := by simpa [inputs] using mi
      rw [values,replace,if_neg keep.2,sub]
      exact scope.1 _ keep.1
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
      exact scope.1 (.inr i) trivial
  have len := free_cost run (run.unifies.instances (fun _ => A.base)) (slots n m)
    (fun _ _ _ _ => slot _) free nd (fun _ _ => slot _) win copies
  rw [slots_length] at len
  simp only [free,List.length_append,List.length_map,names,List.length_ofFn] at len
  unfold budget
  omega

end JCA.Designated.Seed
