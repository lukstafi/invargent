import JCA.Designated.Probes

namespace JCA.Designated.Tracks
open Raw

variable {S X : Type} {rank : S → Nat}
    (root : Tree rank) (R : Rules rank) (u v : Pattern rank X)

/-- The ordinary assignment fixes both observations. At the second
    assignment both must give the same result. Even the port values at
    that assignment are unknown. The two bodies for each payload,
    including each probe, have the very same available arguments. -/
def TwoCalls :=
  ∃ (D : Data rank X) (z : Option X → Row rank (Option X))
    (w : Slot (table root R) (Option X) → Value rank X),
    let compare := Pair (endpoint D v) w
    Probes (endpoint D v) w ∧
    (∀ b i, compare (z b i) (z b (inc i))) ∧
    (∀ x i j, let c := prev false i j
              compare (cons (some x) c root (z (some x) c.2)) (z (some x) i)) ∧
    (∀ x i j, compare (D x (fromTrack .copy i j)) (D x (true,i))) ∧
    (∀ i j, let c := prev true i j
            compare (cell none (ink c) (display D c u) (z none c.2)) (z none i))

theorem two_iff (codes : List (Key rank (Option X) × Bool))
    (full : ∀ s : Slot (table root R) (Option X), code s ∈ codes) :
    TwoCalls root R u v ↔ Requests root R u v := by
  constructor
  · rintro ⟨D,z,w,probes,h,g,c,r⟩
    obtain ⟨σ,p⟩ := permutation probes codes full
    exact ⟨D,z,fun b i => pair_compare p (h b i),
      fun x i j => pair_compare p (g x i j),
      fun x i j => pair_compare p (c x i j),
      fun i j => pair_compare p (r i j)⟩
  · rintro ⟨D,z,h,g,c,r⟩
    exact ⟨D,z,right,fun s => ⟨.port s,.quote (right s),rfl,rfl,rfl⟩,h,g,c,r⟩

/-- Directed reachability with shared data reduces to two observations
    with arbitrary port dependence on both sides. All probe indices
    come from a fixed catalogue independent of the query. -/
theorem two_calls (rules : List (Tree rank × Tree rank))
    (letters : List S) (vars : List X) (all : ∀ s, s ∈ letters) (cover : ∀ x, x ∈ vars) :
    TwoCalls root (system rules) u v ↔ ∃ d, Path (system rules) (u.eval d) (v.eval d) := by
  have full : ∀ b : Option X, b ∈ none :: vars.map some := by
    rintro (_|x)
    · exact .head _
    · exact .tail _ (List.mem_map.mpr ⟨_,cover x,rfl⟩)
  exact (two_iff _ _ _ _ _ (finite root rules letters _ all full)).trans
    (reduction _ _ _ _)

end JCA.Designated.Tracks
