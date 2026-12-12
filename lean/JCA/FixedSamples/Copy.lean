import JCA.FixedSamples.Controls

namespace JCA.FixedSamples.Examples
open Pattern Constants LinearExamples

def same : Relation rank (Fin 2) := fun g => g 0 = g 1

/-- The blank name is shared between the samples. It appears just
    once in each sample, so the samples may instantiate it differently. -/
theorem linear : Independent variables.items [left,right] := by
  simp [Independent,Restricted.Linear]
  decide

theorem shape (g : Fin 2 → Tree rank) : Holds equal g ↔ same g := by
  simp [same,equal,Holds,eval]

theorem possible : Plain [] equal [left,right] := by
  let E : Constraint rank (Fin 2 ⊕ Empty) := [⟨.hole (.inl 0),.hole (.inl 1)⟩]
  have exactCopy : projects E = same := by
    funext g
    simp [same,projects,E,Holds,eval]
    exact ⟨fun h => h.elim fun _ e => e,fun e => ⟨Empty.elim,e⟩⟩
  refine ⟨_,E,?_⟩
  rw [exactCopy]
  refine ⟨fun _ => ⟨⟨fun _ => a,rfl,by simp [Holds]⟩,fun g h _ => (shape g).mpr h⟩,?_⟩
  intro e mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact ⟨fun _ => a,rfl,fun _ => a,fun i => by simp [left]; split <;> simp [eval]⟩
  · exact ⟨fun _ => b,rfl,fun _ => b,fun i => by simp [right]; split <;> simp [eval]⟩

private theorem determined {g h : Fin 2 → Tree rank}
    (lg : same g) (lh : same h) (atZero : g 0 = h 0) : g = h := by
  funext i
  rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i with rfl|rfl
  · exact atZero
  · exact (Eq.symm lg).trans (atZero.trans lh)

/-- On these samples every successful result presents precisely the
    equality relation, even if it used a different auxiliary alphabet. -/
theorem unique_copy {R : Relation rank (Fin 2)}
    (ordinary : Ordinary [] equal R) (cover : LinearExamples.Covers [left,right] R) :
    R = same := by
  have only_eq (g) (h : R g) := (shape g).mp ((ordinary ()).2 g h (by simp [Holds]))
  obtain ⟨x,hx,ρ,ex⟩ := cover left (.head _)
  obtain ⟨y,hy,σ,ey⟩ := cover right (.tail _ (.head _))
  have xa : x 0 = a := by simp [ex,left]
  have yb : y 1 = b := by simp [ey,right]
  funext g
  apply propext
  refine ⟨only_eq g,?_⟩
  intro hg
  cases e : label (g 0) with
  | false =>
    have first : x 0 = g 0 := xa.trans ((label_eq only).mp e.symm)
    exact determined (only_eq x hx) hg first ▸ hx
  | true =>
    have first : y 0 = g 0 :=
      Eq.trans (only_eq y hy) (yb.trans ((label_eq only).mp e.symm))
    exact determined (only_eq y hy) hg first ▸ hy

theorem returns_copy :
    ∃ E, (run only a symbols variables [] equal [left,right]).1 = .success E ∧
      projects E = same := by
  obtain ⟨E,hit⟩ := (run_iff only a symbols variables [] equal [left,right]).mpr
    ⟨linear,possible⟩
  obtain ⟨_,ordinary,cover,_⟩ := run_sound only a symbols variables [] equal [left,right] hit
  exact ⟨E,hit,unique_copy ordinary cover⟩

end JCA.FixedSamples.Examples
