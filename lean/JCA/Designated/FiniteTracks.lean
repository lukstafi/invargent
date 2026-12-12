import JCA.Designated.Scrub

namespace JCA.Designated.Tracks
open Raw

variable {S X : Type} {rank : S → Nat}
    (allow : Key rank (Option X) → Prop) [DecidablePred allow]
    (root : Tree rank) (R : Rules rank) (u v : Pattern rank X)

def Limited :=
  ∃ (D : Data rank X) (z : Option X → Row rank (Option X)),
    let compare := Trimmed allow (table root R) (endpoint D v)
    (∀ x c, scrub allow (D x c) = D x c) ∧
    (∀ b i, scrub allow (z b i) = z b i) ∧
    (∀ b i, compare (z b i) (z b (inc i))) ∧
    (∀ x i j, let c := prev false i j
              compare (cons (some x) c root (z (some x) c.2)) (z (some x) i)) ∧
    (∀ x i j, compare (D x (fromTrack .copy i j)) (D x (true,i))) ∧
    (∀ i j, let c := prev true i j
            compare (cell none (ink c) (display D c u) (z none c.2)) (z none i))

theorem clean_display (D : Data rank X) (c : Shade) (s : Pattern rank X) :
    scrub allow (display D c s) = display (fun x d => scrub allow (D x d)) c s := by
  induction s with
  | hole => rfl
  | node g args ih =>
    rw [display,scrub,display]
    exact congrArg (ctor g (ink c)) (funext ih)

theorem limited (enough : ∀ k, Enabled (table root R) k → allow k) :
    Limited allow root R u v ↔ Requests root R u v := by
  constructor
  · rintro ⟨D,z,_,_,h,g,c,r⟩
    exact ⟨D,z,fun b i => lift_trimmed _ (h b i),fun x i j => lift_trimmed _ (g x i j),
      fun x i j => lift_trimmed _ (c x i j),fun i j => lift_trimmed _ (r i j)⟩
  · rintro ⟨D,z,h,g,c,r⟩
    let F := fun x d => scrub allow (D x d)
    have e (b d) : scrub allow (endpoint D v b d) = endpoint F v b d := by
      cases b with
      | none => exact clean_display allow D d v
      | some => rfl
    refine ⟨F,fun b i => scrub allow (z b i),fun _ _ => fixed ..,fun _ _ => fixed ..,
      fun b i => scrub_compare allow enough e (h b i),?_,
      fun x i j => scrub_compare allow enough e (c x i j),?_⟩
    · intro x i j
      have a := scrub_compare allow enough e (g x i j)
      simp only [cons,scrub,scrub_paint] at a
      exact a
    · intro i j
      have a := scrub_compare allow enough e (r i j)
      simp only [scrub,clean_display] at a
      exact a

open Classical in
/-- All unknown terms and both bodies of every comparison may use just
    the fixed finite catalogue. No extra markers are needed even inside
    the quotes of the two proof expressions. -/
theorem finite_reduction (rules : List (Tree rank × Tree rank))
    (letters : List S) (vars : List X) (all : ∀ s, s ∈ letters) (cover : ∀ x, x ∈ vars) :
    Limited (fun k => k ∈ keys root rules letters (none :: vars.map some))
      root (system rules) u v ↔ ∃ d, Path (system rules) (u.eval d) (v.eval d) := by
  have full : ∀ b : Option X, b ∈ none :: vars.map some := by
    rintro (_|x)
    · exact .head _
    · exact .tail _ (List.mem_map.mpr ⟨_,cover x,rfl⟩)
  exact (limited _ _ _ _ _ (bounded root rules letters _ all full)).trans (reduction _ _ _ _)

end JCA.Designated.Tracks
