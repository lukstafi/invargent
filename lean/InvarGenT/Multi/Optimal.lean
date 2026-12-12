import InvarGenT.Multi.Normal

namespace InvarGenT.Lattice.Multi.Normal
variable {p : Order} {s : List Name} {b : Bool}
open Literal (corner)

/-- Every clause over this language has a single extremal point. -/
theorem corner_region {xs : List (Literal p)}
    (ok : ∀ x ∈ xs, x ∈ Literal.language p s) (v : Point p) :
    (∀ x ∈ xs, x.read v = b) ↔ (order b s).le (corner b xs) v := by
  rw [order_iff]
  constructor
  · intro h y _ bit
    obtain ⟨x,m,le⟩ := (Literal.corner_iff ..).mp bit
    exact Literal.move le v (h x m)
  · intro h x mx
    exact h _ (ok x mx) ((Literal.corner_iff ..).mpr ⟨_,mx,(Literal.order p b).refl _⟩)

theorem corner_spans {ys : Form p} (ok : Uses s ys) (v : Point p) :
    v.val (term b ys) = b ↔ ∃ u ∈ ys.map (corner b), (order b s).le u v := by
  rw [term_iff]
  constructor
  · rintro ⟨xs,m,yes⟩
    exact ⟨_,List.mem_map.mpr ⟨xs,m,rfl⟩,(corner_region (ok xs m) _).mp yes⟩
  · rintro ⟨u,m,le⟩
    obtain ⟨xs,mx,rfl⟩ := List.mem_map.mp m
    exact ⟨xs,mx,(corner_region (ok xs mx) _).mpr le⟩

theorem core_bound {u : Point p} {xs : List (Literal p)}
    (ok : ∀ x ∈ xs, x ∈ Literal.language p s)
    (h : (order b s).le u (corner b xs)) (g : (order b s).le (corner b xs) u) :
    (core b s u).length ≤ xs.length := by
  apply (Literal.order p b).optimal
  · intro x m
    exact ⟨_,List.mem_filter.mpr ⟨ok x m,beq_iff_eq.mpr
      ((corner_region ok u).mpr g x m)⟩,(Literal.order p b).refl x⟩
  · intro y m
    obtain ⟨mem,bit⟩ := List.mem_filter.mp m
    exact (Literal.corner_iff ..).mp ((order_iff ..).mp h y mem (beq_iff_eq.mp bit))

def literals (ys : Form p) := (ys.map List.length).sum

/-- Compression simultaneously minimizes the number of clauses and the
    total number of literal occurrences, among equivalent forms in the
    same direction. This compares the full term functions, also off the
    premise rows. -/
theorem optimal {rows : List (Point p)} {ys : Form p} (ok : Uses s ys)
    (eq : ∀ v : Point p, v.val (term b (compress b s rows)) = v.val (term b ys)) :
    (compress b s rows).length ≤ ys.length ∧
    literals (compress b s rows) ≤ literals ys := by
  let R := order (p:=p) b s
  let cs := ys.map (corner b)
  have same (v : Point p) : (∃ u ∈ rows, R.le u v) ↔ ∃ u ∈ cs, R.le u v :=
    (compress_iff ..).symm.trans ((eq v) ▸ (corner_spans ok v))
  have h : R.spans rows cs := fun x m => (same _).mpr ⟨_,m,R.refl _⟩
  have g : R.spans cs rows := fun x m => (same _).mp ⟨_,m,R.refl _⟩
  constructor
  · simpa only [compress,cs,List.length_map] using R.optimal h g
  · have cover : R.spans (R.minimal rows) cs := by
      intro v m
      obtain ⟨u,mem,le⟩ := h v m
      obtain ⟨x,mx,lt⟩ := R.generates rows _ mem
      exact ⟨_,mx,R.trans lt le⟩
    have matchUp := R.mates (R.independent rows) cover (fun u m => g u (R.subset m))
    simp only [literals,compress,List.map_map]
    apply R.weighted (R.independent rows) (corner b)
    intro u m
    obtain ⟨v,mv,le,ge⟩ := matchUp u m
    obtain ⟨xs,mx,rfl⟩ := List.mem_map.mp mv
    exact ⟨_,mx,le,ge,core_bound (ok _ mx) le ge⟩

end InvarGenT.Lattice.Multi.Normal
