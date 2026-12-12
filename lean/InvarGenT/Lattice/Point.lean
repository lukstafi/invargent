import InvarGenT.Lattice.Decision

namespace InvarGenT.Lattice
variable {p : Order}

def boolDL : DL where
  V := Bool
  le x y := x → y
  bot := false
  top := true
  meet x y := x && y
  join x y := x || y
  refl _ h := h
  trans h g x := g (h x)
  antisymm h g := Bool.eq_iff_iff.mpr ⟨h,g⟩
  least := by simp
  greatest := by simp
  strict := by simp
  lower := by simp [forall_and]
  upper := by simp [or_imp]
  distrib x _ _ := by cases x <;> simp

structure Point (p : Order) where
  w : p.World
  env : Name → Bool

namespace Point
variable (v : Point p)

def atBit : Model p where
  d := boolDL
  g := v.w.val.getMsbD
  order i hi j hj := v.w.property ⟨i,hi⟩ ⟨j,hj⟩

def val (t : Tree p) : Bool := t.eval v.atBit v.env

def satisfies (es : List (Edge p)) := Satisfies v.atBit v.env es

end Point

namespace Model
variable (a : Model p) (ρ : Name → a.d.V)

noncomputable def point (c : a.d.Cut) : Point p := ⟨a.world c,fun x => c.point (ρ x)⟩

theorem evaluate (c : a.d.Cut) (t : Tree p)
    (dec : ∀ x ∈ t.sites a ρ, c.Decides x) :
    (a.point ρ c).val t = c.point (t.eval a ρ) := by
  induction t with
  | name => rfl
  | gen i =>
    change (bits p.k (fun j => c.point (a.g j))).getMsbD i = _
    exact read_bits i.isLt _
  | top => exact c.point_top.symm
  | bot => exact c.point_bot.symm
  | meet l r ih jh =>
    simp only [Tree.sites,List.forall_mem_append] at dec
    rw [Tree.eval,c.meet,← ih dec.1,← jh dec.2]; rfl
  | join l r ih jh =>
    simp only [Tree.sites,List.forall_mem_cons,List.forall_mem_append] at dec
    rw [Tree.eval,c.join dec.1 dec.2.1,← ih dec.2.2.1,← jh dec.2.2.2]; rfl

theorem point_holds {es : List (Edge p)} (ok : Satisfies a ρ es)
    {c : a.d.Cut} (dec : ∀ x ∈ es.flatMap (Edge.sites a ρ), c.Decides x) :
    (a.point ρ c).satisfies es := by
  intro e m
  have both (x) (h : x ∈ e.sites a ρ) := dec x (List.mem_flatMap.mpr ⟨e,m,h⟩)
  change (a.point ρ c).val e.left → (a.point ρ c).val e.right
  rw [a.evaluate ρ c _ (fun _ h => both _ (List.mem_append_left _ h)),
    a.evaluate ρ c _ (fun _ h => both _ (List.mem_append_right _ h))]
  exact c.mono (ok _ m)

/-- Preserve the premises and distinguish any two values. The chosen
    point by itself need not satisfy the negative generator axioms. -/
theorem distinguish {es : List (Edge p)} (ok : Satisfies a ρ es) (e : Edge p)
    (h : ¬e.holds a ρ) :
    ∃ v : Point p, v.satisfies es ∧ ¬ e.holds v.atBit v.env := by
  obtain ⟨c,ds,l,r⟩ := a.select (e.sites a ρ ++ es.flatMap (Edge.sites a ρ)) h
  refine ⟨a.point ρ c,a.point_holds ρ ok (fun _ m => ds _ (List.mem_append_right _ m)),?_⟩
  change ¬((a.point ρ c).val e.left → (a.point ρ c).val e.right)
  simp only [Edge.sites,List.forall_mem_append] at ds
  rw [a.evaluate ρ c _ ds.1.1,a.evaluate ρ c _ ds.1.2]
  exact fun f => r (f l)

end Model
end InvarGenT.Lattice
