import JCA.PairWords.Coverage

namespace JCA.PairWords
open Words Pattern Monadic
open Groups (Port Ports)
variable {S H : Type} {rank : S → Nat} {n : Nat}

/-- A group has just one more coordinate than it has markers. Once
    one coordinate is ground, every variable leaf must be a marker. -/
theorem spare {C : Type} {k : Nat} (leaf : Option (Fin k) → C ⊕ H) (p : Fin k → H)
    (inj : ∀ j l, p j = p l → j = l)
    (cover : ∀ j, ∃ x, leaf x = .inr (p j))
    (r : Option (Fin k)) (fixed : ∀ q, leaf r ≠ .inr q)
    {x q} (atX : leaf x = .inr q) : ∃ j, q = p j := by
  classical
  apply Classical.byContradiction
  intro free
  let ys : List (C ⊕ H) := leaf none :: List.ofFn (fun j => leaf (some j))
  have mem (u) : leaf u ∈ ys := by
    cases u with
    | none => exact .head _
    | some j => exact .tail _ (List.mem_ofFn.mpr ⟨j,rfl⟩)
  let vs := List.ofFn (fun i => (Sum.inr (p i) : C ⊕ H))
  have nd : vs.Nodup := Constants.nodup_ofFn fun i j h => inj i j (Sum.inr.inj h)
  have mark {w} (h : w ∈ vs) : ∃ i, w = .inr (p i) := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
    exact ⟨i,rfl⟩
  have full : (leaf r :: .inr q :: vs).Nodup := by
    simp only [List.nodup_cons,List.mem_cons,not_or]
    refine ⟨⟨fixed q,fun h => ?_⟩,fun h => ?_,nd⟩
    · obtain ⟨i,e⟩ := mark h
      exact fixed _ e
    · obtain ⟨i,e⟩ := mark h
      exact free ⟨i,Sum.inr.inj e⟩
  have bound : (leaf r :: .inr q :: vs).length ≤ ys.length := by
    apply Thesis.Tuples.length_bound full
    intro w h
    rcases List.mem_cons.mp h with rfl | h
    · exact mem r
    rcases List.mem_cons.mp h with rfl | h
    · exact atX ▸ mem x
    obtain ⟨i,e⟩ := mark h
    obtain ⟨u,t⟩ := cover i
    rw [e,← t]
    exact mem _
  simp [ys,vs] at bound
  omega

namespace Test
variable {s : Signature rank} {b : Letter rank} {p : Ports n H} {Y : Family n (Pattern rank H)}
    (t : Test s b p Y) (ne : s.g ≠ b) (mono : Mono rank)

def Fixed (Y : Family n (Pattern rank H)) (i : Fin n) :=
  ∃ u, ∀ q, ¬ occurs q (Y i u)

include t ne mono

theorem only {i : Fin n} (base : Fixed Y i) {u q} (hit : occurs q (Y i u)) :
    ∃ j, q = p i j := by
  obtain ⟨r,ground⟩ := base
  apply spare (fun k => (flatten mono (Y i k)).leaf) (p i) (t.distinct i) _ r _
    ((in_flat mono _ _).mp hit)
  · intro j
    obtain ⟨x,v,h⟩ := t.seen i j
    have := (t.layout ne mono).1 _ _ _ _ h
    subst x
    exact ⟨v,(in_flat mono _ _).mp h⟩
  · exact fun q e => ground q ((in_flat mono _ _).mpr e)

end Test
end JCA.PairWords
