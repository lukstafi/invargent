import JCA.Thesis.FiniteExamples

/- First-order quantifier compatibility corollaries, the inhabited-algebra
   dichotomy join, and focused regression controls for Theorem 4.5R
   (thesis review 2). -/
namespace JCA.Thesis

section FirstOrder

variable {S K X : Type} {F : Signature S K} {L : Language S} {Y V : S → Type}

/-- A closed single-sort query (`premise = []`) is positive exactly when its
    conclusion holds under the ordered nested first-order quantifiers of `q.q`. -/
theorem Query.positive_closed_iff_holds {s : S} (M : Model L V) (q : Query L s)
    (empty : q.premise = []) (init : V s) :
    q.Positive M ↔
      letI : DecidableEq (q.names s) := FiniteSide.namesDec q
      letI : DecidablePred q.q.input := q.dec
      Quantifiers.Holds (A := fun _ => V s) q.q (q.conclusion.Holds M)
        (Quantifiers.orderedNames q.q q.vars) (fun _ => init) := by
  letI : DecidableEq (q.names s) := FiniteSide.namesDec q
  letI : DecidablePred q.q.input := q.dec
  have top : Pure.Holds M q.premise = (fun _ => True) := by
    funext r
    rw [empty]
    simp [Pure.Holds]
  obtain ⟨mem, ordered⟩ := Quantifiers.orderedNames_spec q.q q.cover
  rw [Query.Positive, top, ← Schedule.closed _ init]
  exact (Quantifiers.single q.q (q.conclusion.Holds M) mem ordered (fun _ => init)).symm

/-- Any sound and complete engine translates ordinary nested mixed quantifiers
    directly into acceptance of its compiled single-sort batch. -/
theorem Engine.Correct.positive_holds {alg : Engine F L} {M : Model L V}
    (ok : alg.Correct M) [DecidableEq (Name X Y)] (c : Scope X Y) (D : Formula F L X Y)
    {xs : List (Name X Y)} (all : ∀ i, i ∈ xs)
    (order : Quantifiers.Ordered (Quantifiers.schedule c.q) xs) (init : Row F V X Y) :
    Quantifiers.Holds (Quantifiers.schedule c.q) (fun a => D.Holds M (Quantifiers.row a))
      xs (Quantifiers.flatten init) ↔ Accepted M (alg.positive c D) :=
  (Quantifiers.mixed (D.Holds M) all order init).trans (ok.positive c D).symm

/-- First-order compatibility for the diverse-root compiler (`Engine.general`):
    the mixed nested first-order sentence holds iff unification succeeds,
    `checkFresh` passes, and each compiled single-sort closed query holds under
    its ordered nested first-order quantifiers. -/
theorem Scope.positive_holds [DecidableEq S] [DecidableEq K] [DecidableEq (Name X Y)]
    (M : Model L V) (c : Scope X Y) (D : Formula F L X Y)
    (many : Ty.Diverse F V) (init : ∀ s, V s)
    {xs : List (Name X Y)} (all : ∀ i, i ∈ xs)
    (order : Quantifiers.Ordered (Quantifiers.schedule c.q) xs) :
    letI : DecidableEq X := c.q.types.decEq
    letI : DecidablePred c.q.types.input := c.typeDec
    Quantifiers.Holds (Quantifiers.schedule c.q) (fun a => D.Holds M (Quantifiers.row a))
      xs (Quantifiers.flatten ⟨fun _ => many.choose, fun s _ => init s⟩) ↔
      ∃ d, D.types.solve = some d ∧ c.q.checkFresh d.pat c.types = true ∧
        ∀ s,
          let q := c.closedCall d.pat s (D.purePart d.guard s)
          letI : DecidableEq (q.names s) := FiniteSide.namesDec q
          letI : DecidablePred q.q.input := q.dec
          Quantifiers.Holds (A := fun _ => V s) q.q (q.conclusion.Holds M)
            (Quantifiers.orderedNames q.q q.vars) (fun _ => init s) := by
  letI : DecidableEq X := c.q.types.decEq
  letI : DecidablePred c.q.types.input := c.typeDec
  rw [(Engine.general_correct (L := L) many init).positive_holds c D all order _]
  change Accepted M (c.positive D) ↔ _
  unfold Scope.positive
  cases D.types.solve with
  | none => simp [Accepted]
  | some d =>
    simp only [Option.some.injEq, exists_eq_left']
    by_cases h : c.q.checkFresh d.pat c.types = true
    · simp only [h, ite_true, true_and, Accepted, Batch.Positive]
      exact forall_congr' (fun s => Query.positive_closed_iff_holds M _ rfl (init s))
    · simp [h, Accepted]

/-- First-order compatibility for the single-root product compiler (`Flat.engine`):
    the mixed nested first-order sentence holds iff each componentwise-expanded
    single-sort query holds under its ordered nested first-order quantifiers. -/
theorem Flat.positive_holds [DecidableEq S] [DecidableEq (Name X Y)]
    (d : Flat F) (M : Model L V) (c : Scope X Y) (D : Formula F L X Y)
    (init : ∀ s, V s)
    {xs : List (Name X Y)} (all : ∀ i, i ∈ xs)
    (order : Quantifiers.Ordered (Quantifiers.schedule c.q) xs) :
    Quantifiers.Holds (Quantifiers.schedule c.q) (fun a => D.Holds M (Quantifiers.row a))
      xs (Quantifiers.flatten ⟨fun _ => d.make (fun _ => init _), fun s _ => init s⟩) ↔
      ∀ s,
        let q := d.closed c s (d.purePart D s)
        letI : DecidableEq (q.names s) := FiniteSide.namesDec q
        letI : DecidablePred q.q.input := q.dec
        Quantifiers.Holds (A := fun _ => V s) q.q (q.conclusion.Holds M)
          (Quantifiers.orderedNames q.q q.vars) (fun _ => init s) := by
  rw [(d.engine_correct (L := L) M init).positive_holds c D all order _]
  change (∀ s, (d.closed c s (d.purePart D s)).Positive M) ↔ _
  exact forall_congr' (fun s => Query.positive_closed_iff_holds M _ rfl (init s))

/-- Inhabited finite-tree algebras with inhabited side sorts always admit a
    correct single-sort compiler engine, joining the diverse-root and single-root
    regimes via `Ty.cases_of_inhabited`. -/
theorem Engine.exists_correct_of_inhabited [DecidableEq S] [DecidableEq K]
    (M : Model L V) (inhab : Ty F V) (init : ∀ s, V s) :
    ∃ alg : Engine F L, alg.Correct M := by
  cases inhab.cases_of_inhabited init with
  | inl many => exact ⟨Engine.general F L, Engine.general_correct many init⟩
  | inr h =>
    obtain ⟨d⟩ := h
    exact ⟨d.engine L, d.engine_correct M init⟩

/-- Unified Theorem 4.5R for any inhabited finite-tree algebra with inhabited
    side sorts, joining `combination` and `combination_flat`. -/
theorem combination_of_inhabited {I : Type} [DecidableEq S] [DecidableEq K]
    (jobs : I → Context F L) (e : Stream L) (source : Nat → List (Search.Guess jobs))
    {M : Model L V} (inhab : Ty F V) (init : ∀ s, V s)
    (components : e.Correct M) (covers : ∀ g, ∃ k, g ∈ source k) :
    ∃ alg : Engine F L, ∀ a : Search.Written jobs,
      (∃ n, a ∈ Search.stage jobs alg e.probe source n) ↔ Search.Answer jobs M a := by
  obtain ⟨alg, ok⟩ := Engine.exists_correct_of_inhabited (L := L) M inhab init
  exact ⟨alg, fun a =>
    Search.exhaustive jobs alg e.probe source ok (e.probe_exact init components) covers a⟩

end FirstOrder

namespace Examples

/-! ### Nested example (`Examples.nested`): compiled prefix and literal quantifiers -/

inductive MoveTag where
  | h
  | v
  | frozen (addr : List Nat)
  deriving DecidableEq

private def tagMove {late : Bool} {p : Unit → TypeExpr F L Unit Y} :
    Component.Move (scope late).q p () → MoveTag
  | .inl true => .h
  | .inl false => .v
  | .inr z => .frozen z.path.address

private def tagAtom {late : Bool} {p : Unit → TypeExpr F L Unit Y} :
    Atom L (Component.Move (scope late).q p) () → Option (MoveTag × MoveTag)
  | .eq (.var u) (.var v) => some (tagMove u, tagMove v)
  | .eq .. => none
  | .rel r _ => r.elim

private def nestedCompiled (late : Bool) :
    Option (List (Bool × MoveTag) × List (Option (MoveTag × MoveTag))) :=
  match nested.types.solve with
  | none => none
  | some d =>
    let q := (scope late).closedCall d.pat () (nested.purePart d.guard ())
    letI : DecidableEq (q.names ()) := FiniteSide.namesDec q
    letI : DecidablePred q.q.input := q.dec
    some (
      (Quantifiers.orderedNames q.q q.vars).map fun m => (decide (q.q.input m), tagMove m),
      q.conclusion.map tagAtom)

private def nestedSolvedGuard : Option (Guards (Expr L Y)) :=
  nested.types.solve.map Solution.guard

/-- Unification of `nested` yields `pattern` with two reflexive `v = v` guards
    from rescanning `pair(num(v), num(v))`; `checkFresh` passes in both orders;
    `Frozen.name` moves from timestamp 0 to 1 while keeping addresses `[0, 0]`
    and `[1, 0]`; reading quantifier polarities directly from `q.q.input` via
    `q.dec` yields `∃c₀ ∃c₁ ∀h ∃v` for `scope false` and `∀h ∃c₀ ∃c₁ ∃v` for
    `scope true`, with exact emitted matrix
    `v = h ∧ v = v ∧ v = v ∧ c₀ = v ∧ c₁ = v`. -/
theorem nested_compiled_structure :
    nestedSolvedGuard = some [⟨(), .var false, .var false⟩, ⟨(), .var false, .var false⟩] ∧
    (letI := (scope false).typeDec; (scope false).q.checkFresh (fun _ => pattern) [()] = true) ∧
    (letI := (scope true).typeDec; (scope true).q.checkFresh (fun _ => pattern) [()] = true) ∧
    (letI := (scope true).typeDec;
      (Frozen.list (scope true).q (fun _ => pattern) () [()]).map Frozen.name =
        [(1, [0, 0]), (1, [1, 0])]) ∧
    nestedCompiled false =
      some ([(false, .frozen [0, 0]), (false, .frozen [1, 0]), (true, .h), (false, .v)],
        [some (.v, .h), some (.v, .v), some (.v, .v),
         some (.frozen [0, 0], .v), some (.frozen [1, 0], .v)]) ∧
    nestedCompiled true =
      some ([(true, .h), (false, .frozen [0, 0]), (false, .frozen [1, 0]), (false, .v)],
        [some (.v, .h), some (.v, .v), some (.v, .v),
         some (.frozen [0, 0], .v), some (.frozen [1, 0], .v)]) :=
  ⟨rfl, by decide⟩

private instance instDecEqNameUnitY : DecidableEq (Name Unit Y)
  | .inl (), .inl () => .isTrue rfl
  | .inl (), .inr _ => .isFalse (by intro h; cases h)
  | .inr _, .inl () => .isFalse (by intro h; cases h)
  | .inr ⟨(), a⟩, .inr ⟨(), b⟩ =>
    if h : a = b then .isTrue (by subst h; rfl)
    else .isFalse (by intro eq; cases eq; exact h rfl)

private def nestedOrderFalse : List (Name Unit Y) :=
  [.inl (), .inr ⟨(), true⟩, .inr ⟨(), false⟩]

private def nestedOrderTrue : List (Name Unit Y) :=
  [.inr ⟨(), true⟩, .inl (), .inr ⟨(), false⟩]

private theorem nestedOrderFalse_cover : ∀ i : Name Unit Y, i ∈ nestedOrderFalse := by
  rintro (⟨⟩ | ⟨⟨⟩, b⟩)
  · simp [nestedOrderFalse]
  · cases b <;> simp [nestedOrderFalse]

private theorem nestedOrderTrue_cover : ∀ i : Name Unit Y, i ∈ nestedOrderTrue := by
  rintro (⟨⟩ | ⟨⟨⟩, b⟩)
  · simp [nestedOrderTrue]
  · cases b <;> simp [nestedOrderTrue]

private theorem nestedOrderFalse_ordered :
    Quantifiers.Ordered (Quantifiers.schedule (scope false).q) nestedOrderFalse := by
  simp only [Quantifiers.Ordered, nestedOrderFalse, List.pairwise_cons, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true,
    Quantifiers.Earlier, Quantifiers.schedule, scope]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · exact ⟨by decide, fun h => h.elim, fun _ _ lt => Nat.not_lt_zero _ lt⟩
  · exact ⟨by decide, fun h => h.elim, fun h => by cases h⟩
  · exact ⟨by decide, fun _ _ => by decide, fun h => by cases h⟩
  · exact fun _ h => h.elim

private theorem nestedOrderTrue_ordered :
    Quantifiers.Ordered (Quantifiers.schedule (scope true).q) nestedOrderTrue := by
  simp only [Quantifiers.Ordered, nestedOrderTrue, List.pairwise_cons, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true,
    Quantifiers.Earlier, Quantifiers.schedule, scope]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · exact ⟨by decide, fun _ _ => by decide, fun h => h.elim⟩
  · exact ⟨by decide, fun _ _ => by decide, fun h => by cases h⟩
  · exact ⟨by decide, fun h => h.elim, fun h => by cases h⟩
  · exact fun _ h => h.elim

private theorem nested_holds_row (x : Tree) (h v : Nat) (r : Row F V Unit Y) :
    let a0 := Quantifiers.write (Quantifiers.flatten r) (.inl ()) x
    let a1 := Quantifiers.write a0 (.inr ⟨(), true⟩) h
    let a2 := Quantifiers.write a1 (.inr ⟨(), false⟩) v
    nested.Holds M (Quantifiers.row a2) ↔ x = boxed v ∧ v = h := by
  intro a0 a1 a2
  have hx : (Quantifiers.row a2).types () = x := by
    simp [Quantifiers.row, a2, a1, a0, Quantifiers.write]
  have hh : (Quantifiers.row a2).side () true = h := by
    simp [Quantifiers.row, a2, a1, Quantifiers.write]
  have hv : (Quantifiers.row a2).side () false = v := by
    simp [Quantifiers.row, a2, Quantifiers.write]
  simp only [nested, Formula.Holds, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, Conjunct.Holds, pattern, eval_box, hx]
  change x = boxed (Expr.eval M ((Quantifiers.row a2).side ()) (.var false)) ∧
      (Quantifiers.row a2).side () false = (Quantifiers.row a2).side () true ↔ _
  simp [Expr.eval, hv, hh]

private theorem nested_holds_row_late (h : Nat) (x : Tree) (v : Nat) (r : Row F V Unit Y) :
    let a0 := Quantifiers.write (Quantifiers.flatten r) (.inr ⟨(), true⟩) h
    let a1 := Quantifiers.write a0 (.inl ()) x
    let a2 := Quantifiers.write a1 (.inr ⟨(), false⟩) v
    nested.Holds M (Quantifiers.row a2) ↔ x = boxed v ∧ v = h := by
  intro a0 a1 a2
  have hx : (Quantifiers.row a2).types () = x := by
    simp [Quantifiers.row, a2, a1, Quantifiers.write]
  have hh : (Quantifiers.row a2).side () true = h := by
    simp [Quantifiers.row, a2, a1, a0, Quantifiers.write]
  have hv : (Quantifiers.row a2).side () false = v := by
    simp [Quantifiers.row, a2, Quantifiers.write]
  simp only [nested, Formula.Holds, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, Conjunct.Holds, pattern, eval_box, hx]
  change x = boxed (Expr.eval M ((Quantifiers.row a2).side ()) (.var false)) ∧
      (Quantifiers.row a2).side () false = (Quantifiers.row a2).side () true ↔ _
  simp [Expr.eval, hv, hh]

/-- Unfolding `Quantifiers.Holds` on `nested` produces the literal first-order
    sentences `∃ x, ∀ h, ∃ v, x = boxed v ∧ v = h` (false) and
    `∀ h, ∃ x, ∃ v, x = boxed v ∧ v = h` (true), matching `nested_order`. -/
theorem nested_first_order :
    (¬ ∃ x : Tree, ∀ h : Nat, ∃ v : Nat, x = boxed v ∧ v = h) ∧
    (∀ h : Nat, ∃ x : Tree, ∃ v : Nat, x = boxed v ∧ v = h) := by
  have hFalse :
      Quantifiers.Holds (Quantifiers.schedule (scope false).q)
        (fun a => nested.Holds M (Quantifiers.row a))
        nestedOrderFalse (Quantifiers.flatten (tape 0)) ↔
      ∃ x : Tree, ∀ h : Nat, ∃ v : Nat, x = boxed v ∧ v = h := by
    simp only [Quantifiers.Holds, nestedOrderFalse, Quantifiers.schedule, scope,
      Sum.elim_inl, Sum.elim_inr, Bool.false_eq_true, false_implies, not_false_eq_true,
      true_implies, true_and, not_true_eq_false, and_true]
    exact exists_congr fun x => forall_congr' fun h => exists_congr fun v =>
      nested_holds_row x h v (tape 0)
  have hTrue :
      Quantifiers.Holds (Quantifiers.schedule (scope true).q)
        (fun a => nested.Holds M (Quantifiers.row a))
        nestedOrderTrue (Quantifiers.flatten (tape 0)) ↔
      ∀ h : Nat, ∃ x : Tree, ∃ v : Nat, x = boxed v ∧ v = h := by
    simp only [Quantifiers.Holds, nestedOrderTrue, Quantifiers.schedule, scope,
      Sum.elim_inl, Sum.elim_inr, Bool.false_eq_true, false_implies, not_false_eq_true,
      true_implies, true_and, not_true_eq_false, and_true]
    exact forall_congr' fun h => exists_congr fun x => exists_congr fun v =>
      nested_holds_row_late h x v (tape 0)
  have eqFalse := (Engine.general_correct (L := L) (M := M) many (fun _ => 0)).positive_holds
    (scope false) nested nestedOrderFalse_cover nestedOrderFalse_ordered (tape 0)
  have eqTrue := (Engine.general_correct (L := L) (M := M) many (fun _ => 0)).positive_holds
    (scope true) nested nestedOrderTrue_cover nestedOrderTrue_ordered (tape 0)
  exact ⟨fun yes => nested_order.1 (eqFalse.mp (hFalse.mpr yes)),
    hTrue.mp (eqTrue.mpr nested_order.2)⟩

/-! ### Two-type-coordinate scope builder and focused regression controls -/

abbrev T2 := TypeExpr F L Bool Y
abbrev A2 := Formula F L Bool Y

def pair2 (a b : T2) : T2 :=
  .node .pair (fun i => nomatch i) (fun i => if i.val = 0 then a else b)

def num2 (e : E) : T2 :=
  .node .num (fun _ => e) (fun i => nomatch i)

/-- Parametrised builder for two type coordinates (`false` = `x`, `true` = `u`/`x₂`)
    and two side coordinates (`false` = `v`, `true` = `h`). -/
def scope2 (inX inU : Bool) (tX tU : Nat) (hT : tX ≠ tU)
    (inV inH : Bool) (tV tH : Nat) (hS : tV ≠ tH) : Scope Bool Y where
  q.types := ⟨fun b => if b then inU = true else inX = true,
    fun b => if b then tU else tX,
    by
      intro a b eq
      cases a <;> cases b <;> dsimp at eq
      · rfl
      · exact (hT eq).elim
      · exact (hT eq.symm).elim
      · rfl⟩
  q.side _ := ⟨fun b => if b then inH = true else inV = true,
    fun b => if b then tH else tV,
    by
      intro a b eq
      cases a <;> cases b <;> dsimp at eq
      · rfl
      · exact (hS eq).elim
      · exact (hS eq.symm).elim
      · rfl⟩
  types := [false, true]
  side _ := [false, true]
  allTypes := by intro b; cases b <;> simp
  allSide := by intro _ b; cases b <;> simp
  typeDec b := by cases b <;> dsimp <;> infer_instance
  sideDec _ b := by cases b <;> dsimp <;> infer_instance

/-- Structural rejection (`isNone = true`) rules out a winning strategy in every
    diverse-root model with inhabited side sorts. -/
theorem none_rejects_all_models {X : Type} [DecidableEq X]
    {V : Unit → Type} (M : Model L V) (c : Scope X Y) (D : Formula F L X Y)
    (many : Ty.Diverse F V) (init : ∀ s, V s)
    (hNone : (c.positive D).isNone = true) : ¬ c.q.Wins (D.Holds M) := by
  intro win
  have acc := (c.positive_iff M D many init).mpr win
  cases eq : c.positive D with
  | none => rw [eq] at acc; exact acc
  | some _ => rw [eq] at hNone; contradiction

/-! #### 1. Repeated universal hole in an earlier existential tree: `x = pair(u, u)` -/

def dupHole : A2 := [.types (.hole false) (pair2 (.hole true) (.hole true))]

/-- `∃x (0), ∀u (1)` (side moves unused at 2, 3). -/
def scDupBad : Scope Bool Y :=
  scope2 false true 0 1 (by decide) false false 2 3 (by decide)

/-- `∀u (0), ∃x (1)` (side moves unused at 2, 3). -/
def scDupGood : Scope Bool Y :=
  scope2 false true 1 0 (by decide) false false 2 3 (by decide)

theorem dupHole_bad_none : (scDupBad.positive dupHole).isNone = true := by decide

theorem dupHole_bad_all_models {V : Unit → Type} (M : Model L V)
    (many : Ty.Diverse F V) (init : ∀ s, V s) :
    ¬ scDupBad.q.Wins (dupHole.Holds M) :=
  none_rejects_all_models M scDupBad dupHole many init dupHole_bad_none

theorem dupHole_good_bit :
    bitSolver.probe.batch [()] 0 (scDupGood.positive dupHole) = true := by
  decide +kernel

theorem dupHole_good_wins : scDupGood.q.Wins (dupHole.Holds bits) :=
  (scDupGood.positive_iff bits dupHole bitMany bitSolver.init).mp
    ((bitSolver.batch_zero (sorts := [()]) (by simp) _).mp dupHole_good_bit)

/-! #### 2. Mixed nested universal hole and frozen leaf: `x = pair(u, num(h))` -/

def nestedMixed : A2 := [.types (.hole false) (pair2 (.hole true) (num2 (.var true)))]

/-- `∀u (0), ∀h (1), ∃x (2)`. -/
def scMixedGood : Scope Bool Y :=
  scope2 false true 2 0 (by decide) false true 3 1 (by decide)

/-- `∀h (0), ∃x (1), ∀u (2)`: earlier `p x` contains universal `u`'s hole. -/
def scMixedBadHole : Scope Bool Y :=
  scope2 false true 1 2 (by decide) false true 3 0 (by decide)

/-- `∃x (0), ∀h (1), ∃u (2)`: freshness holds, but the frozen leaf fails the side game. -/
def scMixedBadLeaf : Scope Bool Y :=
  scope2 false false 0 2 (by decide) false true 3 1 (by decide)

theorem nestedMixed_badHole_none : (scMixedBadHole.positive nestedMixed).isNone = true := by
  decide

theorem nestedMixed_badHole_all_models {V : Unit → Type} (M : Model L V)
    (many : Ty.Diverse F V) (init : ∀ s, V s) :
    ¬ scMixedBadHole.q.Wins (nestedMixed.Holds M) :=
  none_rejects_all_models M scMixedBadHole nestedMixed many init nestedMixed_badHole_none

theorem nestedMixed_verdicts :
    (scMixedBadLeaf.positive nestedMixed).isSome = true ∧
    bitSolver.probe.batch [()] 0 (scMixedBadLeaf.positive nestedMixed) = false ∧
    bitSolver.probe.batch [()] 0 (scMixedGood.positive nestedMixed) = true := by
  decide +kernel

theorem nestedMixed_bit_semantics :
    ¬ scMixedBadLeaf.q.Wins (nestedMixed.Holds bits) ∧
    scMixedGood.q.Wins (nestedMixed.Holds bits) := by
  constructor
  · intro win
    have acc := (scMixedBadLeaf.positive_iff bits nestedMixed bitMany bitSolver.init).mpr win
    have h := (bitSolver.batch_zero (sorts := [()]) (by simp) _).mpr acc
    rw [nestedMixed_verdicts.2.1] at h
    contradiction
  · exact (scMixedGood.positive_iff bits nestedMixed bitMany bitSolver.init).mp
      ((bitSolver.batch_zero (sorts := [()]) (by simp) _).mp nestedMixed_verdicts.2.2)

/-! #### 3. Straddling repeated side expression across two existential coordinates -/

/-- `∃x₁ (0), ∀h (1), ∃x₂ (2), ∃v (3)`. -/
def scStraddle : Scope Bool Y :=
  scope2 false false 0 2 (by decide) false true 3 1 (by decide)

def straddleBoth : A2 :=
  [.types (.hole false) (num2 (.var false)),
   .types (.hole true) (num2 (.var false)),
   .side () (.eq (.var false) (.var true))]

def straddleLateOnly : A2 :=
  [.types (.hole true) (num2 (.var false)),
   .side () (.eq (.var false) (.var true))]

/-- Both coordinates expose the same side expression `v` at address `[0]`, yet
    receive distinct frozen names `(0, [0])` and `(2, [0])`. -/
theorem straddle_frozen_names :
    letI := scStraddle.typeDec
    (Frozen.list scStraddle.q (fun _ => num2 (.var false)) () [false, true]).map Frozen.name =
      [(0, [0]), (2, [0])] := by
  decide

theorem straddle_verdicts :
    bitSolver.probe.batch [()] 0 (scStraddle.positive straddleBoth) = false ∧
    bitSolver.probe.batch [()] 0 (scStraddle.positive straddleLateOnly) = true := by
  decide +kernel

theorem straddle_bit_semantics :
    ¬ scStraddle.q.Wins (straddleBoth.Holds bits) ∧
    scStraddle.q.Wins (straddleLateOnly.Holds bits) := by
  constructor
  · intro win
    have acc := (scStraddle.positive_iff bits straddleBoth bitMany bitSolver.init).mpr win
    have h := (bitSolver.batch_zero (sorts := [()]) (by simp) _).mpr acc
    rw [straddle_verdicts.1] at h
    contradiction
  · exact (scStraddle.positive_iff bits straddleLateOnly bitMany bitSolver.init).mp
      ((bitSolver.batch_zero (sorts := [()]) (by simp) _).mp straddle_verdicts.2)

/-! #### 4. One-field (`arity = 1`) single-root `Flat` signature `Box` -/

def boxSig : Signature Unit Unit where
  rank _ := 0
  arity _ := 1
  sort _ _ := ()

def boxFlat : Flat boxSig := ⟨(), fun _ => rfl, rfl⟩

def boxFormula : Formula boxSig L Unit Y :=
  [.types (.hole ()) (.node () (fun _ => .var false) (fun i => nomatch i))]

/-- `∀x (0), ∃v (1)` (`h` unused existential at 2). -/
def scBoxAllEx : Scope Unit Y where
  q.types := ⟨fun _ => True, fun _ => 0, fun {_ _} _ => Subsingleton.elim ..⟩
  q.side _ := ⟨fun _ => False, fun b => if b then 2 else 1, by
    intro a b; cases a <;> cases b <;> simp⟩
  types := [()]
  side _ := [false, true]
  allTypes := by simp
  allSide := by intro _ b; cases b <;> simp
  typeDec _ := .isTrue trivial
  sideDec _ _ := .isFalse id

/-- `∃v (0), ∀x (1)` (`h` unused existential at 2). -/
def scBoxExAll : Scope Unit Y where
  q.types := ⟨fun _ => True, fun _ => 1, fun {_ _} _ => Subsingleton.elim ..⟩
  q.side _ := ⟨fun _ => False, fun b => if b then 2 else 0, by
    intro a b; cases a <;> cases b <;> simp⟩
  types := [()]
  side _ := [false, true]
  allTypes := by simp
  allSide := by intro _ b; cases b <;> simp
  typeDec _ := .isTrue trivial
  sideDec _ _ := .isFalse id

/-- On the one-field `Flat` signature `Box`, `Scope.positive` rejects the valid
    `∀x ∃v. x = Box(v)` (`isNone = true`), while `Flat.engine` accepts `∀x ∃v`
    and rejects `∃v ∀x`. -/
theorem box_flat_verdicts :
    (scBoxAllEx.positive boxFormula).isNone = true ∧
    bitSolver.probe.batch [()] 0 ((boxFlat.engine L).positive scBoxAllEx boxFormula) = true ∧
    bitSolver.probe.batch [()] 0 ((boxFlat.engine L).positive scBoxExAll boxFormula) = false := by
  decide +kernel

theorem box_flat_semantics :
    scBoxAllEx.q.Wins (boxFormula.Holds bits) ∧
    ¬ scBoxExAll.q.Wins (boxFormula.Holds bits) := by
  constructor
  · exact ((boxFlat.engine_correct bits bitSolver.init).positive scBoxAllEx boxFormula).mp
      ((bitSolver.batch_zero (sorts := [()]) (by simp) _).mp box_flat_verdicts.2.1)
  · intro win
    have acc := ((boxFlat.engine_correct bits bitSolver.init).positive scBoxExAll boxFormula).mpr win
    have h := (bitSolver.batch_zero (sorts := [()]) (by simp) _).mpr acc
    rw [box_flat_verdicts.2.2] at h
    contradiction

end Examples
end JCA.Thesis
