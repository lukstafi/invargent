import JCA.Designated.Strong
import JCA.Designated.Present

namespace JCA.Designated.Separation
open Pattern

/-- ∀ k. ∃ z. ∀ u. Substitute for k and test it for escape. -/
abbrev U : Mask 3 := fun i => i ≠ 1
abbrev K : Mask 3 := fun i => i = 0

theorem last : Last U 2 := by
  unfold Last U
  decide

theorem late : ∀ k, K k → ¬ reflexive U 2 k := by decide

variable {S : Type} {rank : S → Nat} (g : S)

def goal (rank : S → Nat) (g : S) : System rank 3 :=
  [⟨hole 0,node g (fun _ => hole 2)⟩]

theorem yes (A : Alphabet rank) (mode : Rule) :
    HasTail U K (reflexive U) K mode (fun _ : Unit => []) (fun _ => goal rank g) := by
  let P : Fin 3 → Pattern rank (Fin 3) :=
    fun i => if i = 0 then node g (fun _ => hole 2) else hole i
  refine (tail_patterns U K (reflexive U) K mode _ _ A (fun i _ _ => refl U i)).mpr
    ⟨_,P,?_,fun _ => ⟨?_,?_⟩⟩
  · intro i hi
    have eq : i = 2 := by unfold retained U K at hi; omega
    subst i
    refine ⟨2,by simp [P],?_⟩
    intro j lt keep
    simp only [P,if_neg (show j ≠ 0 from keep),occurs]
    omega
  · exact ⟨_,⟨fun _ => A.base,fun _ => rfl⟩,by simp [Holds]⟩
  · rintro t ⟨θ,h⟩ _
    rw [funext h]
    simp [Holds,goal,P,eval]

theorem no (A : Alphabet rank) (nonempty : 0 < rank g) (mode : Rule)
    (pub : Comparison 3) (priv : Mask 3) :
    ¬ HasLead U K (reflexive U) K mode (fun _ : Unit => []) (fun _ => goal rank g)
      pub priv := by
  have restricted : Restricted K (goal rank g) := by
    intro i hi
    cases (show i = 0 from hi)
    obtain ⟨a,bad⟩ := A.avoid g
    refine ⟨a,?_⟩
    intro t ok eq
    exact bad _ (eq.symm.trans (ok _ (.head _)))
  intro yes
  obtain ⟨t,h⟩ := all_independent A last (by decide : ¬ K 2) (fun _ hk => hk)
    late restricted yes
  have row (x) : t 0 = Tree.node g (fun _ => x) := by
    have eq := h x _ (.head _)
    simpa [goal,eval,setAt] using eq
  obtain ⟨a,b,ne⟩ := Maximal.different A
  exact ne (congrFun (eq_of_heq (Tree.node.inj ((row a).symm.trans (row b))).2) ⟨0,nonempty⟩)

/-- Round 19 §5, extended to branching constructors and to the strong
    rule alone. The negative direction ranges over all presentations. -/
theorem separation (A : Alphabet rank) (nonempty : 0 < rank g) (mode : Rule)
    (pub : Comparison 3) (priv : Mask 3) :
    HasTail U K (reflexive U) K mode (fun _ : Unit => []) (fun _ => goal rank g) ∧
    ¬ HasLead U K (reflexive U) K mode (fun _ : Unit => []) (fun _ => goal rank g)
      pub priv := ⟨yes g A mode,no g A nonempty mode pub priv⟩

end JCA.Designated.Separation

namespace JCA.Designated.OrderSeparation
open Pattern

/-- Single universal designated variable `∀ k. ⊤ ⇒ k = a`. Under the
    strict order `k <_Q u` no universal designated variable may appear in
    any non-tautological atom, separating strict from reflexive escape
    under both trailing and leading validity. -/
abbrev U : Mask 1 := fun _ => True
abbrev K : Mask 1 := fun _ => True

variable {S : Type} {rank : S → Nat}

def goal (a : Tree rank) : System rank 1 :=
  [⟨hole 0,lift a⟩]

private theorem eq_zero (i : Fin 1) : i = 0 := Fin.ext (by omega)

private theorem other_tree (A : Alphabet rank) : ∃ v : Tree rank, v ≠ A.base := by
  obtain ⟨a,b,ne⟩ := Maximal.different A
  by_cases h : a = A.base
  · exact ⟨b,fun eq => ne (h.trans eq.symm)⟩
  · exact ⟨a,h⟩

theorem yes_tail (A : Alphabet rank) (mode : Rule) :
    HasTail U K (reflexive U) K mode (fun _ : Unit => []) (fun _ => goal A.base) := by
  let P : Fin 1 → Pattern rank Empty := fun _ => lift A.base
  refine (tail_patterns U K (reflexive U) K mode _ _ A (fun i _ _ => refl U i)).mpr
    ⟨Empty,P,?_,fun _ => ⟨?_,?_⟩⟩
  · intro i hi
    exact (hi.2 trivial).elim
  · refine ⟨fun _ => A.base,⟨Empty.elim,fun _ => ?_⟩,by simp [Holds]⟩
    simp [P,eval_lift]
  · rintro t ⟨θ,h⟩ _
    intro e m
    cases List.mem_singleton.mp m
    simpa [P,eval,eval_lift] using h 0

theorem yes_lead (A : Alphabet rank) (mode : Rule)
    (pub : Comparison 1) (priv : Mask 1) :
    HasLead U K (reflexive U) K mode (fun _ : Unit => []) (fun _ => goal A.base) pub priv := by
  refine ⟨Empty,embed (goal A.base),?_,?_,?_⟩
  · apply both_suffice
    · intro e m
      left
      rintro ⟨k,_,hit⟩ u _ _
      exact ⟨k,trivial,hit,eq_zero u ▸ eq_zero k ▸ refl U 0⟩
    · refine ⟨⟨by simp [embed,goal,head?,embedEq,Eqn.map],?_⟩,?_⟩
      · intro e m
        obtain rfl := List.mem_singleton.mp (by simpa [embed,goal] using m)
        refine ⟨by simp [embedEq,Eqn.map,head?,sub],?_⟩
        intro x occ
        have o := (mem_vars ..).mp occ
        rw [embedEq,Eqn.map,sub_lift] at o
        exact (no_lift A.base x o).elim
      · intro e _ k _ _ u _ _
        exact eq_zero u ▸ eq_zero k ▸ refl U 0
  · refine ⟨fun _ => lift A.base,?_,?_⟩
    · intro i _ x occ
      exact (no_lift A.base x occ).elim
    · intro b
      refine ⟨fun t => t,⟨fun _ _ _ => rfl,fun _ _ _ hi => (hi trivial).elim⟩,?_⟩
      intro t e m
      obtain rfl := List.mem_singleton.mp (by simpa [specialized,embed,goal] using m)
      simp [embedEq,Eqn.map,replace,sub,sub_lift]
  · intro _
    refine ⟨⟨fun _ => A.base,⟨Empty.elim,?_⟩,by simp [Holds]⟩,?_⟩
    · exact (embed_holds (goal A.base) _ _).mpr (by
        intro e m
        cases List.mem_singleton.mp m
        simp [eval,eval_lift])
    · rintro t ⟨b,h⟩ _
      exact (embed_holds (goal A.base) t b).mp h

theorem no_weak_strict (A : Alphabet rank) {X : Type} {E : Matrix rank 1 X}
    (esc : Weak U K (strict U) E)
    (ans : Answers (fun _ : Unit => []) (fun _ => goal A.base) (projects E)) : False := by
  obtain ⟨g,⟨b,sat⟩,_⟩ := (ans ()).1
  obtain ⟨v,ne⟩ := other_tree A
  have alt : Holds E (Sum.elim (fun _ => v) b) := by
    intro e m
    rcases esc e m with scope | valid
    · have unused : ¬ Uses e 0 := by
        intro h0
        obtain ⟨k,_,_,lt⟩ := scope ⟨0,trivial,h0⟩ 0 trivial h0
        exact not_strict_refl U 0 (eq_zero k ▸ lt)
      have agree (p : Pattern rank (Var 1 X)) (no : ¬ occurs (.inl 0) p) :
          p.eval (Sum.elim (fun _ => v) b) = p.eval (Sum.elim g b) := by
        apply congr_eval
        rintro (i|x) occ
        · exact (no (eq_zero i ▸ occ)).elim
        · rfl
      rw [agree e.lhs (fun h => unused ((uses_iff e 0).mpr (.inl h))),
          agree e.rhs (fun h => unused ((uses_iff e 0).mpr (.inr h)))]
      exact sat e m
    · obtain ⟨play,legal,win⟩ := valid b
      have eq : play (fun _ => v) = fun _ => v := by
        funext i
        exact legal.1 (fun _ => v) i trivial
      have h := win (fun _ => v) e (.head _)
      rwa [eq] at h
  have hit := (ans ()).2 (fun _ => v) ⟨b,alt⟩ (by simp [Holds]) _ (.head _)
  exact ne (by simpa [goal,eval,eval_lift] using hit)

theorem no_strong_strict (A : Alphabet rank) {X : Type} {E : Matrix rank 1 X}
    (esc : Strong U K (strict U) E)
    (ans : Answers (fun _ : Unit => []) (fun _ => goal A.base) (projects E)) : False := by
  have free : some (.inl (0 : Fin 1)) ∉ E.map head? := by
    intro hit
    obtain ⟨e,m,head⟩ := List.mem_map.mp hit
    have lhs : e.lhs = hole (.inl 0) := (head_iff e _).mp head
    have used : Uses e 0 := (uses_iff e 0).mpr (.inl (by rw [lhs]; rfl))
    exact not_strict_refl U 0 (esc.2 e m 0 trivial head 0 trivial used)
  obtain ⟨v,ne⟩ := other_tree A
  obtain ⟨s,sat,unassigned⟩ := solved_assign esc.1 (fun _ => v)
  have proj : projects E (fun i => s (.inl i)) := by
    refine ⟨fun x => s (.inr x),?_⟩
    have eq : Sum.elim (fun i => s (.inl i)) (fun x => s (.inr x)) = s := by
      funext x; cases x <;> rfl
    rwa [eq]
  have hit := (ans ()).2 _ proj (by simp [Holds]) _ (.head _)
  have eqv : s (.inl 0) = v := unassigned (.inl 0) free
  exact ne (eqv.symm.trans (by simpa [goal,eval,eval_lift] using hit))

theorem no_escape_strict (A : Alphabet rank) {X : Type} {E : Matrix rank 1 X} {mode : Rule}
    (esc : Escape U K (strict U) mode E)
    (ans : Answers (fun _ : Unit => []) (fun _ => goal A.base) (projects E)) : False := by
  cases mode with
  | weak => exact no_weak_strict A esc ans
  | strong => exact no_strong_strict A esc ans
  | both => exact no_weak_strict A esc.1 ans

theorem strict_vs_reflexive (A : Alphabet rank) (mode : Rule)
    (pub : Comparison 1) (priv : Mask 1) :
    HasTail U K (reflexive U) K mode (fun _ : Unit => []) (fun _ => goal A.base) ∧
    HasLead U K (reflexive U) K mode (fun _ : Unit => []) (fun _ => goal A.base) pub priv ∧
    ¬ HasTail U K (strict U) K mode (fun _ : Unit => []) (fun _ => goal A.base) ∧
    ¬ HasLead U K (strict U) K mode (fun _ : Unit => []) (fun _ => goal A.base) pub priv :=
  ⟨yes_tail A mode, yes_lead A mode pub priv,
   fun ⟨_,_,esc,_,ans⟩ => no_escape_strict A esc ans,
   fun ⟨_,_,esc,_,ans⟩ => no_escape_strict A esc ans⟩

end JCA.Designated.OrderSeparation
