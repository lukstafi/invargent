import JCA.Constants.Recover

namespace JCA.Constants
open Pattern Colouring

variable {S H : Type} {rank : S → Nat} {n m k : Nat}

namespace Pair
variable (K : Pair rank) (G : Graph n m)

/-- Unused palette coordinates need only admit the colour premise.
    The edge rows require distinct endpoints, even if several palette
    coordinates happen to be aliases. -/
def Labelling (P : Names k n → Pattern rank H) :=
  (∃ ρ, ∀ i, (P (palette n i)).eval ρ = K.light) ∧
    (∀ v, ∃ p, P (vertex k v) = hole p ∧ ∃ i, P (palette n i) = hole p) ∧
    (∀ e, P (vertex k (G.src e)) ≠ P (vertex k (G.dst e)))

theorem pattern_iff (P : Names k n → Pattern rank H) :
    Answers (K.D G k) (K.C k n) (inst P) ↔ K.Labelling G P := by
  constructor
  · intro yes
    obtain ⟨ρ,lit,_⟩ := palette_light yes
    refine ⟨⟨ρ,lit⟩,?_,?_⟩
    · intro v
      obtain ⟨p,bare⟩ := vertex_parameter yes v
      exact ⟨p,bare,visible yes bare⟩
    · intro e same
      obtain ⟨g,⟨τ,eq⟩,pre⟩ := (yes (.edge e)).1
      obtain ⟨l,d⟩ := (K.edge G g e).mp pre
      rw [eq,same] at l
      rw [eq] at d
      exact K.different (l.symm.trans d)
  · rintro ⟨⟨ρ,lit⟩,get,apart⟩ row
    cases row with
    | vertices =>
      refine ⟨⟨_,read_inst P (fun _ => K.dark),(K.vertices ..).mpr ?_⟩,by simp [C,Holds]⟩
      intro v
      obtain ⟨_,bare,_⟩ := get v
      simp only [read,bare,eval]
    | colours =>
      refine ⟨⟨_,read_inst P ρ,(K.colours ..).mpr lit⟩,?_⟩
      rintro g ⟨τ,eq⟩ pre
      apply (K.all_light g).mpr
      intro v
      obtain ⟨_,h,i,p⟩ := get v
      rw [eq,h,← p,← eq]
      exact (K.colours ..).mp pre i
    | edge e =>
      classical
      obtain ⟨p,left,_⟩ := get (G.src e)
      obtain ⟨q,right,_⟩ := get (G.dst e)
      have ne : q ≠ p := fun eq => apart e (left.trans (eq ▸ right.symm))
      let τ := fun x => if x = p then K.light else K.dark
      refine ⟨⟨_,read_inst P τ,(K.edge ..).mpr ?_⟩,by simp [C,Holds]⟩
      simp [read,left,right,eval,τ,ne]

def template (rank : S → Nat) (c : Fin n → Fin k) : Names k n → Pattern rank (Fin k) :=
  Fin.addCases (motive := fun _ => Pattern rank (Fin k)) hole (fun v => hole (c v))

@[simp] theorem template_palette (c : Fin n → Fin k) (i) :
    template rank c (palette n i) = hole i := Fin.addCases_left _

@[simp] theorem template_vertex (c : Fin n → Fin k) (v) :
    template rank c (vertex k v) = hole (c v) := Fin.addCases_right _

theorem construct {c : Fin n → Fin k} (ok : Proper G c) :
    Answers (K.D G k) (K.C k n) (inst (template rank c)) := by
  apply (K.pattern_iff ..).mpr
  refine ⟨⟨fun _ => K.light,?_⟩,fun v => ⟨c v,template_vertex c v,c v,template_palette c _⟩,?_⟩
  · simp [eval]
  · intro e
    simpa using ok e

end Pair
end JCA.Constants
