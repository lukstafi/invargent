import JCA.Constants.Rows

namespace JCA.Constants
open Pattern Colouring

variable {S H : Type} {rank : S → Nat} {n m k : Nat}

def read (P : Names k n → Pattern rank H) (ρ : H → Tree rank) (i : Names k n) :=
  (P i).eval ρ

theorem read_inst (P : Names k n → Pattern rank H) (ρ : H → Tree rank) :
    inst P (read P ρ) := ⟨ρ,fun _ => rfl⟩

namespace Pair
variable {K : Pair rank} {G : Graph n m} {P : Names k n → Pattern rank H}
    (ok : Answers (K.D G k) (K.C k n) (inst P))
include ok

theorem palette_light :
    ∃ ρ, (∀ i, (P (palette n i)).eval ρ = K.light) ∧
      ∀ v, (P (vertex k v)).eval ρ = K.light := by
  obtain ⟨g,inst,pre⟩ := (ok .colours).1
  have post := (ok .colours).2 _ inst pre
  obtain ⟨ρ,eq⟩ := inst
  exact ⟨ρ,fun i => (eq _).symm.trans ((K.colours G g).mp pre i),
    fun v => (eq _).symm.trans ((K.all_light g).mp post v)⟩

theorem vertex_parameter (v : Fin n) : ∃ p, P (vertex k v) = hole p := by
  obtain ⟨g,⟨τ,eq⟩,pre⟩ := (ok .vertices).1
  obtain ⟨_,_,lit⟩ := palette_light ok
  exact K.variable_leaf (lit v) ((eq _).symm.trans ((K.vertices G g).mp pre v))

/-- A missing colour would leave a parameter that could change
    without changing the palette premise. -/
theorem visible {p : H} {v : Fin n} (bare : P (vertex k v) = hole p) :
    ∃ i, P (palette n i) = hole p := by
  classical
  obtain ⟨ρ,lit,_⟩ := palette_light ok
  by_cases hit : ∃ i, P (palette n i) = hole p
  · exact hit
  let τ := fun q => if q = p then K.dark else ρ q
  have pre : Holds (K.D G k .colours) (read P τ) := by
    apply (K.colours ..).mpr
    intro i
    refine (congr_eval _ ?_).trans (lit i)
    intro q occ
    have ne : q ≠ p := by
      rintro rfl
      exact hit ⟨i,as_leaf (lit i) occ⟩
    exact if_neg ne
  have post := (ok .colours).2 _ (read_inst P τ) pre
  have forced := (K.all_light _).mp post v
  exact (K.different (by simpa [read,bare,eval,τ] using forced.symm)).elim

/-- A colour is read from each vertex's parameter. For adjacent
    vertices the edge premise forces these parameters to differ. -/
theorem recover :
    ∃ c : Fin n → Fin k, Proper G c ∧
      ∀ v, ∃ p, P (vertex k v) = hole p ∧ P (palette n (c v)) = hole p := by
  have pick (v : Fin n) : ∃ i, ∃ p,
      P (vertex k v) = hole p ∧ P (palette n i) = hole p := by
    obtain ⟨p,bare⟩ := vertex_parameter ok v
    obtain ⟨i,eq⟩ := visible ok bare
    exact ⟨i,p,bare,eq⟩
  let c := fun v => (pick v).choose
  refine ⟨c,?_,fun v => (pick v).choose_spec⟩
  intro e clash
  obtain ⟨p,src,ps⟩ := (pick (G.src e)).choose_spec
  obtain ⟨q,dst,qs⟩ := (pick (G.dst e)).choose_spec
  have same : p = q := hole.inj (ps.symm.trans ((congrArg (fun i => P (palette n i)) clash).trans qs))
  subst q
  obtain ⟨g,⟨ρ,eq⟩,pre⟩ := (ok (.edge e)).1
  obtain ⟨a,b⟩ := (K.edge G g e).mp pre
  rw [eq,src] at a
  rw [eq,dst] at b
  exact K.different (a.symm.trans b)

end Pair
end JCA.Constants
