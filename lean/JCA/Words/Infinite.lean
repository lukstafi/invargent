import JCA.Words.Relations

namespace JCA.Words.Infinite
open Pattern

inductive Coordinate where
  | h | y | z

variable {S H : Type} {rank : S → Nat}
    (s : Signature rank) (mono : ∀ a, rank a ≤ 1)

/-- The marker test alone needs just two rows. The conclusion of the
    first row is an identity. -/
def D : Bool → Constraint rank Coordinate
  | false => [⟨.hole .h,step s.g (.hole .z)⟩]
  | true => [⟨.hole .y,.hole .z⟩]

def C : Bool → Constraint rank Coordinate
  | false => [⟨.hole .h,.hole .h⟩]
  | true => [⟨.hole .h,lift s.base⟩]

/-- Each word fixes a family parametrized by the marker h. -/
def family (w : List (Letter rank)) : Relation rank Coordinate :=
  fun v => v .y = applyWord w (v .h) ∧ v .z = applyWord w s.base

def points (w : List (Letter rank)) (t : Tree rank) : Coordinate → Tree rank
  | .h => t
  | .y => applyWord w t
  | .z => applyWord w s.base

theorem exact_rep (w : List (Letter rank)) {P : Coordinate → Pattern rank H} {x : H}
    (h : P .h = .hole x) (y : P .y = spell w (.hole x))
    (z : P .z = lift (applyWord w s.base)) : inst P = family s w := by
  funext v
  apply propext
  constructor
  · rintro ⟨θ,val⟩
    simp [family,val,h,y,z,Pattern.eval]
  · rintro ⟨left,right⟩
    refine ⟨fun _ => v .h,fun c => ?_⟩
    cases c <;> simp [h,y,z,left,right,Pattern.eval]

theorem solution (w : List (Letter rank)) : Solution (D s) (C s) (family s w) := by
  let P : Coordinate → Pattern rank Unit := fun
    | .h => .hole ()
    | .y => spell w (.hole ())
    | .z => lift (applyWord w s.base)
  have cover (c : Coordinate) : c ∈ [.h,.y,.z] := by cases c <;> simp
  refine ⟨⟨_,_,(graph_presents cover P).eq.trans
    (exact_rep s w (x := ()) rfl rfl rfl)⟩,fun d => ?_⟩
  cases d with
  | false =>
    refine ⟨⟨points s w (next s.g (applyWord w s.base)),⟨rfl,rfl⟩,?_⟩,?_⟩
    · simp [D,Holds,points,Pattern.eval]
    · simp [C,Holds]
  | true =>
    refine ⟨⟨points s w s.base,⟨rfl,rfl⟩,?_⟩,?_⟩
    · simp [D,Holds,points,Pattern.eval]
    · rintro v ⟨y,z⟩ eq
      simp [D,Holds,Pattern.eval,y,z] at eq
      simpa [C,Holds,Pattern.eval] using left_cancel w eq

theorem shared {w u : List (Letter rank)} {g} (h : family s w g) (k : family s u g) :
    w = u := right_cancel s.base (h.2.symm.trans k.2)

private theorem misses {T : Type} (f : Nat → T)
    (inj : ∀ {n m}, f n = f m → n = m) (rs : List T) :
    ∃ n, ∀ m, n ≤ m → f m ∉ rs := by
  induction rs with
  | nil => exact ⟨0,by simp⟩
  | cons r rs ih =>
    obtain ⟨n,h⟩ := ih
    by_cases inRange : ∃ k, f k = r
    · obtain ⟨k,rfl⟩ := inRange
      refine ⟨n+k+1,fun m ge mem => ?_⟩
      rcases List.mem_cons.mp mem with eq | t
      · have := inj eq
        omega
      · exact h m (by omega) t
    · refine ⟨n,fun m ge mem => ?_⟩
      exact (List.mem_cons.mp mem).elim (fun eq => inRange ⟨m,eq⟩) (h m ge)

include mono

theorem classify (R : Relation rank Coordinate) :
    Solution (D s) (C s) R ↔ ∃ w, R = family s w := by
  constructor
  · rintro ⟨⟨B,E,rfl⟩,ok⟩
    obtain ⟨_,sat,_⟩ := (ok false).1
    obtain ⟨P,pres⟩ := presents_of_sat sat
    rw [pres.eq] at ok ⊢
    obtain ⟨v,⟨θ,hi⟩,growth⟩ := (ok false).1
    obtain ⟨u,⟨ρ,lo⟩,meet⟩ := (ok true).1
    have pin (φ : _ → Tree rank) (eq : (P .y).eval φ = (P .z).eval φ) :
        (P .h).eval φ = s.base := by
      have := (ok true).2 (fun x => (P x).eval φ) ⟨φ,fun _ => rfl⟩
      simpa [D,C,Holds,Pattern.eval,eq] using this
    simp [D,Holds,Pattern.eval,hi,lo] at growth meet
    obtain ⟨x,h⟩ : ∃ x, P .h = .hole x := by
      have ground := pin ρ meet
      cases e : P .h with
      | hole x => exact ⟨x,rfl⟩
      | node a args =>
        rw [e] at ground growth
        exact (s.diff ((Tree.node.inj ground).1.symm.trans (Tree.node.inj growth).1)).elim
    rw [h] at growth
    have hold : ∀ φ, (P .y).eval φ = (P .z).eval φ → φ x = s.base :=
      fun φ eq => by simpa [h,Pattern.eval] using pin φ eq
    obtain ⟨w,y⟩ := chain mono (s.forced ⟨θ,growth⟩ ⟨ρ,meet⟩ hold)
    simp only [y,eval_spell,Pattern.eval] at meet hold
    exact ⟨w,exact_rep s w h y (s.auxiliary mono ⟨ρ,meet⟩ hold)⟩
  · rintro ⟨w,rfl⟩
    exact solution s w

theorem maximal (w : List (Letter rank)) : Maximal (D s) (C s) (family s w) := by
  refine ⟨solution s w,fun T h sub => ?_⟩
  obtain ⟨u,rfl⟩ := (classify s mono T).mp h
  have val : family s w (points s w s.base) := ⟨rfl,rfl⟩
  exact congrArg (family s) (shared s (sub _ val) val)

/-- Any finite list of answers misses a maximal one. -/
theorem incomplete (rs : List (Relation rank Coordinate))
    (ok : ∀ R ∈ rs, Solution (D s) (C s) R) :
    ∃ w, Maximal (D s) (C s) (family s w) ∧ ∀ R ∈ rs, ¬(∀ g, family s w g → R g) := by
  let f := fun n => family s (List.replicate n s.g)
  have inj {n m} (eq : f n = f m) : n = m := by
    have val : family s (List.replicate n s.g) (points s (List.replicate n s.g) s.base) :=
      ⟨rfl,rfl⟩
    have matchVal : f m (points s (List.replicate n s.g) s.base) := by rw [← eq]; exact val
    simpa using congrArg List.length (shared s val matchVal)
  obtain ⟨n,outside⟩ := misses f inj rs
  have max := maximal s mono (List.replicate n s.g)
  exact ⟨_,max,fun R mem sub => outside n (Nat.le_refl _) ((show R = f n from max.2 _ (ok R mem) sub) ▸ mem)⟩

end JCA.Words.Infinite
