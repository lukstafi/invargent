import Std

namespace InvarGenT.Lattice

/-- A nontrivial bounded distributive lattice. No finiteness or
    decidability assumption on its carrier. -/
structure DL where
  V : Type
  le : V → V → Prop
  bot : V
  top : V
  meet : V → V → V
  join : V → V → V
  refl : ∀ x, le x x
  trans : ∀ {x y z}, le x y → le y z → le x z
  antisymm : ∀ {x y}, le x y → le y x → x = y
  least : ∀ x, le bot x
  greatest : ∀ x, le x top
  strict : ¬le top bot
  lower : ∀ x y z, le x (meet y z) ↔ le x y ∧ le x z
  upper : ∀ x y z, le (join x y) z ↔ le x z ∧ le y z
  distrib : ∀ x y z, meet x (join y z) = join (meet x y) (meet x z)

namespace DL
variable {d : DL}

theorem meetL (d : DL) (x y : d.V) : d.le (d.meet x y) x :=
  ((d.lower ..).mp (d.refl _)).1

theorem meetR (d : DL) (x y : d.V) : d.le (d.meet x y) y :=
  ((d.lower ..).mp (d.refl _)).2

theorem joinL (d : DL) (x y : d.V) : d.le x (d.join x y) :=
  ((d.upper ..).mp (d.refl _)).1

theorem joinR (d : DL) (x y : d.V) : d.le y (d.join x y) :=
  ((d.upper ..).mp (d.refl _)).2

structure Cut (d : DL) where
  lo : d.V
  hi : d.V
  gap : ¬d.le lo hi

namespace Cut
variable (c : Cut d)

def Extends (b : Cut d) := d.le b.lo c.lo ∧ d.le c.hi b.hi
def Decides (x : d.V) := d.le c.lo x ∨ d.le x c.hi

theorem keep {b : Cut d} (ext : c.Extends b) {x : d.V} (h : c.Decides x) : b.Decides x :=
  h.imp (d.trans ext.1) (fun hx => d.trans hx ext.2)

theorem refine_one (x : d.V) : ∃ b, c.Extends b ∧ b.Decides x := by
  by_cases hit : d.le (d.meet c.lo x) c.hi
  · have no : ¬d.le c.lo (d.join c.hi x) := by
      intro h
      have eq := d.distrib c.lo c.hi x
      apply c.gap
      apply d.trans ((d.lower ..).mpr ⟨d.refl c.lo,h⟩)
      rw [eq]
      exact (d.upper ..).mpr ⟨d.meetR _ _,hit⟩
    exact ⟨⟨c.lo,_,no⟩,⟨d.refl _,d.joinL _ _⟩,.inr (d.joinR _ _)⟩
  · exact ⟨⟨_,c.hi,hit⟩,⟨d.meetL _ _,d.refl _⟩,.inl (d.meetR _ _)⟩

theorem refine_list (xs : List d.V) : ∃ b, c.Extends b ∧ ∀ x ∈ xs, b.Decides x := by
  induction xs generalizing c with
  | nil => exact ⟨c,⟨d.refl _,d.refl _⟩,by simp⟩
  | cons x xs ih =>
    obtain ⟨b,e,h⟩ := c.refine_one x
    obtain ⟨a,f,g⟩ := ih b
    exact ⟨a,⟨d.trans f.1 e.1,d.trans e.2 f.2⟩,List.forall_mem_cons.mpr ⟨b.keep f h,g⟩⟩

/-- On a finite set of interest the cut behaves like a prime filter.
    Its characteristic function need not preserve arbitrary joins. -/
noncomputable def point (x : d.V) : Bool := by classical exact decide (d.le c.lo x)

@[simp] theorem point_iff (x : d.V) : c.point x ↔ d.le c.lo x := by
  classical simp [point]

theorem mono {x y : d.V} (h : d.le x y) (px : c.point x) : c.point y :=
  (c.point_iff _).mpr (d.trans ((c.point_iff _).mp px) h)

@[simp] theorem point_bot : c.point d.bot = false := by
  rw [Bool.eq_false_iff,Ne,point_iff]; exact fun h => c.gap (d.trans h (d.least _))

@[simp] theorem point_top : c.point d.top = true := (c.point_iff _).mpr (d.greatest _)

theorem meet (x y : d.V) : c.point (d.meet x y) = (c.point x && c.point y) := by
  rw [Bool.eq_iff_iff]; simp [d.lower]

theorem join {x y : d.V} (dx : c.Decides x) (dy : c.Decides y) :
    c.point (d.join x y) = (c.point x || c.point y) := by
  rw [Bool.eq_iff_iff]; simp only [point_iff,Bool.or_eq_true]
  constructor
  · intro h
    rcases dx with l | l
    · exact .inl l
    rcases dy with r | r
    · exact .inr r
    exact (c.gap (d.trans h ((d.upper ..).mpr ⟨l,r⟩))).elim
  · exact fun h => h.elim (fun l => d.trans l (d.joinL ..)) (fun r => d.trans r (d.joinR ..))

end Cut
end DL
end InvarGenT.Lattice
