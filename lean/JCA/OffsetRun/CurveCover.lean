import JCA.OffsetRun.Curves
import JCA.OffsetRun.Necessity

namespace JCA.OffsetRun.Curve
variable {n r m p : Nat}

private theorem pigeonhole (more : n+2*r < m)
    (U : Fin n → Fin m → Prop) (V : Fin r → Fin m → Prop)
    (single : ∀ x a b, U x a → U x b → a = b)
    (two : ∀ x a b c, V x a → V x b → V x c → a ≠ b → a ≠ c → b ≠ c → False)
    (all : ∀ j, (∃ x, U x j) ∨ ∃ x, V x j) : False := by
  let zero : Fin m := ⟨0,by omega⟩
  have left (x) : ∃ a, ∀ j, U x j → j = a := by
    by_cases h : ∃ a, U x a
    · obtain ⟨a,e⟩ := h
      exact ⟨a,fun j u => single x j a u e⟩
    · exact ⟨zero,fun j u => (h ⟨j,u⟩).elim⟩
  have right (x) : ∃ a b, ∀ j, V x j → j = a ∨ j = b := by
    by_cases h : ∃ a, V x a
    · obtain ⟨a,e⟩ := h
      by_cases k : ∃ b, V x b ∧ b ≠ a
      · obtain ⟨b,f,ne⟩ := k
        refine ⟨a,b,fun j v => ?_⟩
        by_cases ja : j = a
        · exact .inl ja
        by_cases jb : j = b
        · exact .inr jb
        exact (two x j b a v f e jb ja ne).elim
      · exact ⟨a,a,fun j v => .inl (Classical.byContradiction fun ne => k ⟨j,v,ne⟩)⟩
    · exact ⟨zero,zero,fun j v => (h ⟨j,v⟩).elim⟩
  obtain ⟨f,hf⟩ := Classical.skolem.mp left
  obtain ⟨g,e⟩ := Classical.skolem.mp right
  obtain ⟨h,hg⟩ := Classical.skolem.mp e
  let ys := List.ofFn f ++ List.ofFn g ++ List.ofFn h
  have nd := Constants.nodup_ofFn (f := @id (Fin m)) (fun _ _ e => e)
  have le : (List.ofFn (@id (Fin m))).length ≤ ys.length := by
    apply Thesis.Tuples.length_bound nd
    intro j _
    simp only [ys,List.mem_append,List.mem_ofFn]
    rcases all j with ⟨x,u⟩|⟨x,v⟩
    · exact .inl (.inl ⟨x,(hf x j u).symm⟩)
    · rcases hg x j v with a|b
      · exact .inl (.inr ⟨x,a.symm⟩)
      · exact .inr ⟨x,b.symm⟩
  simp only [ys,List.length_append,List.length_ofFn] at le
  omega

def label (p : Nat) (i : Fin r) (j : Fin m) := mark p (i.val+1) j.val

/-- Each auxiliary value hits at most one point, each translated group
    at most two, unless the correct origin occurs. -/
theorem detect (more : n+2*r < m) (hp : Primes.Prime p) (big : m < p)
    (i : Fin r) (z : Int) (Z : Fin n → Int) (Y : Fin r → Int)
    (all : ∀ j : Fin m, (∃ x, z + label p i j = Z x) ∨
      ∃ x u, z + label p i j = Y x + label (m := m) p x u) : z = Y i := by
  apply Classical.byContradiction
  intro miss
  apply pigeonhole more (fun x j => z + label p i j = Z x)
    (fun x j => ∃ u, z + label p i j = Y x + label (m := m) p x u) _ _ all
  · intro x a b ha hb
    exact Fin.ext (injective (by omega : 0 < p)
      (i := i.val+1) (by unfold label at ha hb; omega))
  · rintro x a b c ⟨u,hu⟩ ⟨v,hv⟩ ⟨w,hw⟩ ab ac bc
    unfold label at hu hv hw
    have il := i.isLt
    have xl := x.isLt
    obtain ⟨e,f⟩ := three (i := i.val+1) hp (by omega) (Nat.succ_pos i.val)
      (by omega) (x := x.val+1) (by omega)
      (Nat.lt_trans a.isLt big) (Nat.lt_trans b.isLt big) (Nat.lt_trans c.isLt big)
      (Nat.lt_trans u.isLt big) (fun h => ab (Fin.ext h)) (fun h => ac (Fin.ext h))
      (fun h => bc (Fin.ext h)) (v := v.val) (w := w.val) (by omega) (by omega)
    obtain rfl : i = x := Fin.ext (Nat.succ.inj e)
    obtain rfl : a = u := Fin.ext f
    exact miss (by omega)

theorem covers (hp : Primes.Prime p) (big : 3*n+1 < p) :
    Coverage.Covers (label (m := 3*n+1) (r := n) p) :=
  detect (by omega) hp big

end JCA.OffsetRun.Curve
