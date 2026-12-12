import JCA.Chains.Compile

namespace JCA.Chains
variable {I C X Y : Type}

/-- The j-th projection of a tuple cell, extended by the empty tuple
    outside cells. No hypothesis has a cell at either root. -/
def view (j : Fin 2) : Closed I C → Closed I C
  | .node .cell args => args j
  | _ => nil

@[simp] theorem view_copy (j : Fin 2) (i : I) (t : Data C) : view j (copy i t) = nil := by
  cases t <;> rfl

theorem view_rule (j : Fin 2) (a : C) (first : I) (r : Rule I C) :
    view j (r.left a) = view j (r.right a first) := by
  cases r with
  | use => simp [Rule.left,Rule.right]
  | _ => rfl

namespace System
variable [DecidableEq I] [DecidableEq C] {R : System I C X} {first : I}
    {g : Goal} {s t u v : Closed I C}

theorem fork_congr (h : R.Conv first g s t) (k : R.Conv first g u v) :
    R.Conv first g (fork s u) (fork t v) := by
  apply Binary.Problem.Converts.node
  intro j
  change R.Conv first g (if j.val = 0 then s else u) (if j.val = 0 then t else v)
  split <;> assumption

theorem cell_congr (h : R.Conv first g s t) (k : R.Conv first g u v) :
    R.Conv first g (cell s u) (cell t v) := by
  apply Binary.Problem.Converts.node
  intro j
  change R.Conv first g (if j.val = 0 then s else u) (if j.val = 0 then t else v)
  split <;> assumption

/-- Convenient induction principle for semantic invariants. A hypothesis
    comes with its original tag and an exact membership proof. -/
theorem induction_conv (P : Closed I C → Closed I C → Prop)
    (refl : ∀ x, P x x) (symm : ∀ {x y}, P x y → P y x)
    (trans : ∀ {x y z}, P x y → P y z → P x z)
    (rule : ∀ r, R.Admissible r → r.enabled g = true →
      P (r.left R.base) (r.right R.base first))
    (node : ∀ a (xs ys : Fin (arity a) → Closed I C),
      (∀ j, R.Conv first g (xs j) (ys j)) → (∀ j, P (xs j) (ys j)) →
      P (.node a xs) (.node a ys))
    (h : R.Conv first g s t) : P s t := by
  exact Binary.Problem.Converts.rec (R := R.target first) (i := g)
    (motive := fun a b _ => P a b)
    refl (fun _ ih => symm ih) (fun _ _ ih jh => trans ih jh)
    (fun _ mem => rule _ (R.lookup_ok first mem) mem.2.2)
    (fun a {xs ys} orig => node a xs ys orig) h

theorem view_congr (j : Fin 2) (h : R.Conv first g s t) :
    R.Conv first g (view j s) (view j t) := by
  refine induction_conv (fun a b => R.Conv first g (view j a) (view j b))
    (fun _ => .refl _) (fun e => .symm e) (fun e f => .trans e f) ?_ ?_ h
  · intro r _ _
    rw [view_rule]
    exact .refl _
  · intro a xs ys all _
    cases a with
    | cell => exact all j
    | _ => exact .refl _

theorem pack_iff {f k : Y → Closed I C} (ys : List Y) :
    R.Conv first g (pack (ys.map f)) (pack (ys.map k)) ↔
      ∀ y ∈ ys, R.Conv first g (f y) (k y) := by
  induction ys with
  | nil => exact ⟨fun _ _ h => (by cases h),fun _ => .refl _⟩
  | cons y ys ih =>
    rw [List.forall_mem_cons,← ih]
    exact ⟨fun h => ⟨view_congr 0 h,view_congr 1 h⟩,fun h => cell_congr h.1 h.2⟩

theorem all_iff {f k : Y → Closed I C} (ys : Binary.Cover Y) :
    R.Conv first g (pack (ys.items.map f)) (pack (ys.items.map k)) ↔
      ∀ y, R.Conv first g (f y) (k y) := by
  rw [pack_iff]
  exact ⟨fun h y => h y (ys.complete y),fun h y _ => h y⟩

variable (R first)

theorem fill_sub (d : Y → Closed I C) (p : Open I C Y) :
    Binary.fill (L := R.alphabet) d p = p.sub d := by
  induction p with
  | hole => rfl
  | node a xs ih =>
    rw [Binary.fill,Pattern.sub]
    exact congrArg (Pattern.node a) (funext ih)

/-- The three unbundled goals for an arbitrary ground substitution. -/
structure Components (d : I × X → Closed I C) : Prop where
  test : ∀ i, R.Conv first .test ((paint i (R.lhs i)).sub d) ((paint i (R.rhs i)).sub d)
  colour : ∀ p : I × X, R.Conv first .colour (d p) (atom p.1 R.base)
  sync : ∀ p : I × X, R.Conv first .synchronize (d p) (d (first,p.2))

theorem components_iff (d : I × X → Closed I C) :
    (R.target first).Solves d ↔ R.Components first d := by
  change (∀ g, R.Conv first g (Binary.fill (L := R.alphabet) d (R.leftGoal g))
    (Binary.fill (L := R.alphabet) d (R.rightGoal first g))) ↔ _
  simp only [fill_sub]
  have eq (g : Goal) :
      R.Conv first g ((R.leftGoal g).sub d) ((R.rightGoal first g).sub d) ↔
      match g with
      | .test => ∀ i, R.Conv first .test
          ((paint i (R.lhs i)).sub d) ((paint i (R.rhs i)).sub d)
      | .colour => ∀ p : I × X, R.Conv first .colour (d p) (atom p.1 R.base)
      | .synchronize => ∀ p : I × X, R.Conv first .synchronize (d p) (d (first,p.2)) := by
    cases g <;> simp only [leftGoal,rightGoal,sub_pack,List.map_map,Function.comp_def,
      Pattern.sub,sub_atom,all_iff]
  constructor
  · intro h
    exact ⟨(eq .test).mp (h _),(eq .colour).mp (h _),(eq .synchronize).mp (h _)⟩
  · intro c g
    apply (eq g).mpr
    cases g
    · exact c.test
    · exact c.colour
    · exact c.sync

end System
end JCA.Chains
