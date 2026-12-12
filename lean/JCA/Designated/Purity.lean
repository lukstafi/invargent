import JCA.Designated.Tracks

namespace JCA.Designated.Tracks
open Raw

variable {S B : Type} {rank : S → Nat}
    {R : Bool → Rules rank} {goal : B → Shade → Raw rank B} {c d : Shade}

def Badge (c : Shade) : Raw rank B → Prop
  | .ink d => adj c d
  | .mark u v _ => u ≠ v ∧ adj c u ∧ adj c v
  | _ => False

def Plain (c : Shade) : Raw rank B → Prop
  | .ctor _ t xs => Badge c t ∧ ∀ i, Plain c (xs i)
  | .mark u v _ => u ≠ v ∧ adj c u ∧ adj c v
  | _ => False

theorem painted (h : adj c d) (x : Tree rank) : Plain (B := B) c (paint d x) := by
  induction x with
  | node _ _ ih => exact ⟨h,ih⟩

theorem marker_ok {x : Raw rank B} {u v : Shade} (e : owner x = some c)
    (ne : u ≠ v) (h : adj u v) (a : owner x = some u ∨ owner x = some v) :
    u ≠ v ∧ adj c u ∧ adj c v := by
  rw [e] at a
  rcases a with l | r
  · cases Option.some.inj l
    exact ⟨ne,refl _,h⟩
  · cases Option.some.inj r
    exact ⟨ne,symm h,refl _⟩

theorem badge {t} (h : Near R goal (ink c) t) : Badge c t := by
  generalize e : ink c = u at h
  cases h with
  | same => rw [← e]; exact refl c
  | shade a => cases e; exact a
  | marker _ ne h a => cases e; exact marker_ok (x := ink c) (B := B) (rank := rank) rfl ne h a
  | @change _ _ x _ | @reverse _ _ x _ => cases x; cases e
  | _ => cases e


theorem paint_root {x : Tree rank} {t} {a} (e : paint (B := B) c x = t) (h : owner t = some a) :
    c = a := Option.some.inj ((owner_paint c x).symm.trans ((congrArg owner e).trans h))

theorem plain {x : Tree rank} {t} (h : Near R goal (paint c x) t) : Plain c t := by
  generalize e : paint c x = l at h
  induction h generalizing x with
  | same => rw [← e]; exact painted (refl _) _
  | shade | endAt | last | more | byCell | unmark => cases x; cases e
  | change a _ =>
    cases (paint_inj e).1
    exact painted (step_adj a) _
  | reverse a _ =>
    cases (paint_inj e).1
    exact painted (symm (step_adj a)) _
  | byCtor tag _ _ ih =>
    cases x with
    | node g args =>
      rw [paint] at e
      cases e
      exact ⟨badge tag,fun i => ih i rfl⟩
  | marker _ ne h a =>
    exact marker_ok ((congrArg owner e.symm).trans (owner_paint _ _)) ne h a

variable (r : Arc) (i : Index)

theorem no_marker {u v : Shade}
    (h : ∀ j, u ≠ v ∧ adj (fromTrack r i j) u ∧ adj (fromTrack r i j) v) : False :=
  (h 0).1 ((rigid r i u (fun j => (h j).2.1)).trans (rigid r i v (fun j => (h j).2.2)).symm)

theorem badge_forced {t : Raw rank B} (h : ∀ j, Badge (fromTrack r i j) t) :
    t = ink (into r i) := by
  cases t with
  | ink c => exact congrArg _ (rigid r i c h)
  | mark => exact (no_marker r i h).elim
  | _ => exact (show False from h 0).elim

theorem forced {t : Raw rank B} (h : ∀ j, Plain (fromTrack r i j) t) :
    ∃ x, t = paint (into r i) x := by
  induction t with
  | ctor g tag args _ ih =>
    have each (k) := ih k (fun j => (h j).2 k)
    refine ⟨.node g (fun k => (each k).choose),?_⟩
    rw [paint,badge_forced r i (t := tag) (fun j => (h j).1)]
    exact congrArg _ (funext fun k => (each k).choose_spec)
  | mark => exact (no_marker r i h).elim
  | _ => exact (show False from h 0).elim

theorem read {x y : Tree rank} (h : Near R goal (paint c x) (paint d y)) (rev : ¬ step d c) :
    Parallel (R c.1) x y ∧ (¬ step c d → x = y) := by
  generalize a : paint c x = l at h
  generalize b : paint d y = t at h
  induction h generalizing x y with
  | same =>
    cases (paint_inj (a.trans b.symm)).2
    exact ⟨.stay _,fun _ => rfl⟩
  | shade | endAt | last | more | byCell | unmark => cases x; cases a
  | marker => cases y; cases b
  | change s rule =>
    obtain ⟨e,f⟩ := paint_inj a
    obtain ⟨g,h⟩ := paint_inj b
    cases e; cases f; cases g; cases h
    exact ⟨.root rule,fun ne => (ne s).elim⟩
  | reverse s _ =>
    cases (paint_inj a).1
    cases (paint_inj b).1
    exact (rev s).elim
  | byCtor _ _ _ ih =>
    cases x with
    | node g xs =>
      cases y with
      | node f ys =>
        rw [paint] at a b
        cases a; cases b
        exact ⟨.children (fun i => (ih i rfl rfl).1),
          fun ne => congrArg _ (funext fun i => (ih i rfl rfl).2 ne)⟩

end JCA.Designated.Tracks
