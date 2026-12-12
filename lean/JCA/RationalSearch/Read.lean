import JCA.RationalSearch.Bisim

namespace JCA.RationalSearch
variable {S V : Type} {rank : S → Nat} {n : Nat} [DecidableEq S]
    (δ : Graph rank n) (ζ : V → Fin n)

/-- Literal interpretation in a graph. A variable names its assigned
    state. A constructor must appear as that state's instruction. -/
def read : Fin n → Pattern rank V → Bool
  | i, .hole x => decide (i = ζ x)
  | i, .node f args =>
    if h : (δ i).1 = f then
      let children : Fin (rank f) → Fin n := h ▸ (δ i).2
      (range (rank f)).items.all (fun j => read (children j) (args j))
    else false

theorem read_node (i : Fin n) {f : S} (args : Fin (rank f) → Pattern rank V) :
    read δ ζ i (.node f args) = true ↔
      ∃ us, δ i = ⟨f,us⟩ ∧ ∀ j, read δ ζ (us j) (args j) = true := by
  rw [read]
  generalize δ i = v
  obtain ⟨g,us⟩ := v
  simp only
  by_cases eq : g = f
  · subst g
    simp [List.all_eq_true,(range _).complete]
  · rw [dif_neg eq]
    exact ⟨fun h => by contradiction,fun ⟨_,h,_⟩ => (eq (congrArg Sigma.fst h)).elim⟩

theorem read_eval (i : Fin n) (p : Pattern rank V) (m : read δ ζ i p = true) :
    Rational.eval (tree δ ∘ ζ) p = tree δ i := by
  induction p generalizing i with
  | hole x =>
    have eq := of_decide_eq_true (show decide (i = ζ x) = true from m)
    rw [eq]
    rfl
  | node f args ih =>
    obtain ⟨us,h,ok⟩ := (read_node δ ζ i args).mp m
    rw [Rational.eval,unfold_tree δ i,h]
    exact congrArg (Rational.Tree.node f) (funext fun j => ih j _ (ok j))

/-- Each premise equation has a common state. The two sides of a
    conclusion equation need only have bisimilar states. -/
def active (D : Constraint rank V) :=
  D.all fun e => (range n).items.any fun i => read δ ζ i e.lhs && read δ ζ i e.rhs

def consequence (C : Constraint rank V) :=
  let R := bisim δ
  C.all fun e => (range n).items.all fun i => (range n).items.all fun j =>
    !(read δ ζ i e.lhs && read δ ζ j e.rhs) || decide ((i,j) ∈ R)

theorem active_iff (D : Constraint rank V) :
    active δ ζ D = true ↔ ∀ e ∈ D, ∃ i, read δ ζ i e.lhs = true ∧ read δ ζ i e.rhs = true := by
  simp [active,(range _).complete]

theorem active_holds {D : Constraint rank V} (ok : active δ ζ D = true) :
    Rational.Holds D (tree δ ∘ ζ) := by
  intro e mem
  obtain ⟨i,l,r⟩ := (active_iff δ ζ D).mp ok e mem
  exact (read_eval δ ζ i _ l).trans (read_eval δ ζ i _ r).symm

theorem consequence_iff (C : Constraint rank V) :
    consequence δ ζ C = true ↔ ∀ e ∈ C, ∀ i j,
      read δ ζ i e.lhs = true → read δ ζ j e.rhs = true → tree δ i = tree δ j := by
  simp only [consequence,List.all_eq_true,(range _).complete,true_implies,
    Bool.or_eq_true,Bool.not_eq_true,decide_eq_true_eq,bisim_iff]
  refine forall_congr' fun e => forall_congr' fun _ => forall_congr' fun i =>
    forall_congr' fun j => ?_
  cases read δ ζ i e.lhs <;> cases read δ ζ j e.rhs <;> simp

theorem consequence_of_holds {C : Constraint rank V} (h : Rational.Holds C (tree δ ∘ ζ)) :
    consequence δ ζ C = true := by
  apply (consequence_iff ..).mpr
  intro e m i j l r
  rw [← read_eval δ ζ i _ l,← read_eval δ ζ j _ r,h _ m]

end JCA.RationalSearch
