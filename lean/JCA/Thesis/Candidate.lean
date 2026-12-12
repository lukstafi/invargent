import JCA.Thesis.Scope

namespace JCA.Thesis

variable {S K X : Type} {F : Signature S K} {L : Language S} {Y V : S → Type}

abbrev Checks (L : Language S) := List (Option (Batch L))

def Checks.Pass (M : Model L V) (xs : Checks L) := ∀ c ∈ xs, Accepted M c

namespace Policy

variable (P : Policy F L X Y) (M : Model L V)
    (B : Branches F L X Y) (A : Formula F L X Y) (w : Witness F L X Y)

/-- A fixed written presentation and witness tuple. Branches and escape
    see the original atoms. Only validity sees the simultaneous action. -/
structure Admissible : Prop where
  form : P.format A
  legal : P.Legal w
  fresh : ∀ u, P.fresh u → ¬ P.designated u ∧ u ∉ B.names
  ordinary : ∀ b ∈ B, Live (fun r => b.1.Holds M r ∧ A.Holds M r) (b.2.Holds M)
  validity : P.validity.q.Wins (fun r => A.Holds M (w.act M r))
  weak : P.weak → ∀ a ∈ A, ¬ P.closure.q.Wins (fun r => a.Holds M r) → P.Weak a
  strong : P.strong → ∀ a ∈ A, P.Strong a

def Answer := ∃ σ, P.Admissible M B A σ

def staticOK :=
  P.format A && P.legalOK w &&
    P.names.all (fun u => !(P.fresh u) || !(P.designated u)) &&
    B.names.all (fun u => !(P.fresh u)) &&
    (!(P.strong) || A.all P.strongOK)

theorem static_iff :
    P.staticOK B A w ↔ P.format A ∧ P.Legal w ∧
      (∀ u, P.fresh u → ¬ P.designated u ∧ u ∉ B.names) ∧
      (P.strong → ∀ a ∈ A, P.Strong a) := by
  simp only [staticOK,Bool.and_eq_true,P.legalOK_iff,List.all_eq_true,
    Bool.or_eq_true,Bool.not_eq_true',Bool.eq_false_iff,P.strongOK_iff]
  constructor
  · rintro ⟨⟨⟨⟨form,l⟩,names⟩,disjoint⟩,strong⟩
    exact ⟨form,l,fun u hu => ⟨(names u (P.names_cover u)).resolve_left
      (fun miss => miss hu),fun mem => disjoint u mem hu⟩,
      fun h => strong.resolve_left (fun miss => miss h)⟩
  · rintro ⟨form,l,fresh,strong⟩
    refine ⟨⟨⟨⟨form,l⟩,?_⟩,fun u mem h => (fresh u h).2 mem⟩,?_⟩
    · intro u _
      by_cases h : P.fresh u
      · exact .inr (fresh u h).1
      · exact .inl h
    · by_cases h : P.strong
      · exact .inr (strong h)
      · exact .inl h

variable [DecidableEq S] [DecidableEq K] [DecidableEq X]

def ordinaryChecks : Checks L :=
  B.map fun b => P.validity.strict (b.1 ++ A) b.2

def escapeChecks : Checks L :=
  (A.filter fun a => P.weak && !(P.weakOK a)).map fun a => P.closure.positive [a]

/-- Each candidate produces a finite list of finite batches. An empty
    batch over no side sorts is successful. A structural rejection
    produces none and must fail even then. -/
def compile : Checks L :=
  if P.staticOK B A w then
    P.validity.positive (A.map w.subst) :: (P.ordinaryChecks B A ++ P.escapeChecks A)
  else [none]

theorem ordinary_iff (many : Ty.Diverse F V) :
    (P.ordinaryChecks B A).Pass M ↔
      ∀ b ∈ B, Live (fun r => b.1.Holds M r ∧ A.Holds M r) (b.2.Holds M) := by
  simp only [ordinaryChecks,Checks.Pass,List.forall_mem_map,
    P.validity.strict_iff M _ _ many]
  have eq (D : Formula F L X Y) :
      Formula.Holds M (D ++ A) = (fun r => D.Holds M r ∧ A.Holds M r) :=
    funext (fun _ => propext (Formula.append M))
  simp only [eq]

theorem escape_iff (many : Ty.Diverse F V) (init : ∀ s, V s) :
    (P.escapeChecks A).Pass M ↔
      (P.weak → ∀ a ∈ A, ¬ P.closure.q.Wins (fun r => a.Holds M r) → P.Weak a) := by
  have eq (a : Conjunct F L X Y) :
      Formula.Holds M [a] = fun r => a.Holds M r := by
    funext r; simp [Formula.Holds]
  simp only [escapeChecks,Checks.Pass,List.forall_mem_map,List.mem_filter,
    Bool.and_eq_true,Bool.not_eq_true',P.closure.positive_iff M _ many init,eq]
  constructor
  · intro h hw a mem fail
    apply Classical.byContradiction
    intro bad
    exact fail (h a ⟨mem,hw,Bool.eq_false_iff.mpr (mt (P.weakOK_iff a).mp bad)⟩)
  · rintro h a ⟨mem,weak,bad⟩
    apply Classical.byContradiction
    intro fail
    exact Bool.eq_false_iff.mp bad ((P.weakOK_iff a).mpr (h weak a mem fail))

/-- Theorem 4.5R, correctness and completeness for a fixed presentation.
    Every obligation is asked of a single sort. -/
theorem compile_iff (many : Ty.Diverse F V) (init : ∀ s, V s) :
    (P.compile B A w).Pass M ↔ P.Admissible M B A w := by
  have eq : Formula.Holds M (A.map w.subst) = (fun r => A.Holds M (w.act M r)) :=
    funext (fun r => propext (w.apply_all M r A))
  unfold compile
  split
  · rename_i ok
    obtain ⟨form,l,fresh,strong⟩ := (P.static_iff B A w).mp ok
    have valid := P.validity.positive_iff M (A.map w.subst) many init
    rw [eq] at valid
    have ord := P.ordinary_iff M B A many
    have esc := P.escape_iff M A many init
    constructor
    · intro h
      exact ⟨form,l,fresh,ord.mp (fun c m => h c
        (List.mem_cons.mpr (.inr (List.mem_append_left _ m)))),
        valid.mp (h _ (List.mem_cons_self ..)),
        esc.mp (fun c m => h c (List.mem_cons.mpr (.inr (List.mem_append_right _ m)))),
        strong⟩
    · intro a c mem
      rcases List.mem_cons.mp mem with rfl | m
      · exact valid.mpr a.validity
      · exact (List.mem_append.mp m).elim (ord.mpr a.ordinary c) (esc.mpr a.weak c)
  · rename_i bad
    constructor
    · intro h; exact (show False from h none (by simp)).elim
    · intro a
      exact (bad ((P.static_iff B A w).mpr ⟨a.form,a.legal,a.fresh,a.strong⟩)).elim

end Policy
end JCA.Thesis
