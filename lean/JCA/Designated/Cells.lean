import JCA.Designated.Purity

namespace JCA.Designated.Tracks
open Raw

variable {S B : Type} {rank : S → Nat}
    {R : Bool → Rules rank} {goal : B → Shade → Raw rank B} {c d : Shade} {b : B}

def cons (b : B) (c : Shade) (x : Tree rank) (t : Raw rank B) := cell b (ink c) (paint c x) t

def Next (R : Bool → Rules rank) (goal : B → Shade → Raw rank B)
    (b : B) (c : Shade) (x : Tree rank) (s : Raw rank B) : Raw rank B → Prop
  | .cell a u y t => b = a ∧ Badge c u ∧ Near R goal (paint c x) y ∧ Near R goal s t
  | .stop a d => b = a ∧ step c d ∧ goal b c = paint c x ∧ s = stop b c
  | .mark u v _ => u ≠ v ∧ adj c u ∧ adj c v
  | _ => False

theorem split_cons {x : Tree rank} {s t} (h : Near R goal (cons b c x s) t) :
    Next R goal b c x s t := by
  generalize e : cons b c x s = l at h
  cases h with
  | same => rw [← e]; exact ⟨rfl,refl _,.same _,.same _⟩
  | @change _ _ x _ | @reverse _ _ x _ => cases x; cases e
  | last h =>
    unfold cons finish at e
    obtain ⟨rfl,e',f,g⟩ := cell.inj e
    cases ink.inj e'
    exact ⟨rfl,h,f.symm,g⟩
  | byCell tag head tail =>
    cases e
    exact ⟨rfl,badge tag,head,tail⟩
  | marker _ ne h a => cases e; exact marker_ok (x := cons b c x s) rfl ne h a
  | _ => cases e

variable {phase : Bool}
abbrev prev (phase : Bool) (i : Index) (j : Fin 3) := fromTrack (.time phase) i j

inductive Form (b : B) (c : Shade) : Raw rank B → Prop
  | endOf : Form b c (stop b c)
  | item (x s) : Form b c (cons b c x s)

theorem shape {x : Tree rank} {s : Fin 3 → Raw rank B} {t : Raw rank B}
    {i : Index} (h : ∀ j, Near R goal (cons b (prev phase i j) x (s j)) t) :
    Form b (phase,i) t := by
  have hr (j) := split_cons (h j)
  cases t with
  | stop a d =>
    cases (hr 0).1
    have same : d = (phase,i) := rigid (.time phase) i d (fun j => step_adj (hr j).2.1)
    cases same
    exact .endOf
  | cell a u y t =>
    cases (hr 0).1
    have same : u = ink (phase,i) := badge_forced (.time phase) i (fun j => (hr j).2.1)
    obtain ⟨v,eq⟩ := forced (.time phase) i (t := y) (fun j => plain (hr j).2.2.1)
    rw [same,eq]
    exact .item _ _
  | mark => exact (no_marker (.time phase) i hr).elim
  | _ => exact (show False from hr 0).elim

theorem no_mix {x y} (h : Near R goal (stop b c) (cons b d x y)) : step d c := by
  generalize e : cons b d x y = t at h
  generalize eq : stop b c = l at h
  cases h with
  | @change _ _ x _ | @reverse _ _ x _ => cases x; cases eq
  | more s =>
    cases eq
    cases ink.inj (cell.inj e).2.1
    exact s
  | unmark => cases eq
  | marker => cases e
  | same => cases eq; cases e
  | endAt => cases e
  | _ => cases eq

theorem sync {i : Index} {s t} (a : Form b (phase,i) s) (d : Form b (phase,inc i) t)
    (h : Near R goal s t) :
    (s = stop b (phase,i) → t = stop b (phase,inc i)) ∧
    ∀ x y, s = cons b (phase,i) x y → ∃ z, t = cons b (phase,inc i) x z := by
  obtain ⟨no,rev⟩ := next phase i
  cases a with
  | endOf =>
    cases d with
    | endOf => exact ⟨fun _ => rfl,fun _ _ e => by cases e⟩
    | item => exact (rev (no_mix h)).elim
  | item x y =>
    cases d with
    | endOf => exact (no (split_cons h).2.1).elim
    | item u z =>
      have e := (read (c := (phase,i)) (d := (phase,inc i))
        (x := x) (y := u) (split_cons h).2.2.1 rev).2 no
      refine ⟨(fun q => by cases q),?_⟩
      intro v t eq
      cases (paint_inj (cell.inj eq).2.2.1).2
      rw [e]
      exact ⟨_,rfl⟩

end JCA.Designated.Tracks
