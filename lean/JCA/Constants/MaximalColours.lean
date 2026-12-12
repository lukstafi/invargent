import JCA.Constants.Reduction
import JCA.Constants.Relations

namespace JCA.Constants.Pair
open Pattern Colouring

variable {S : Type} {rank : S → Nat} {n m k : Nat}
    {K : Pair rank} {G : Graph n m} {U : Names k n → Prop}
    {R : Relation rank (Names k n)}

theorem copies (c : Fin n → Fin k) (g : Names k n → Tree rank) :
    inst (template rank c) g ↔ ∀ v, g (vertex k v) = g (palette n (c v)) := by
  constructor
  · rintro ⟨ρ,eq⟩ v
    rw [eq,eq,template_palette,template_vertex]
  · intro ok
    refine ⟨fun i => g (palette n i),?_⟩
    intro i
    cases i using Fin.addCases with
    | left i => simp [template,palette,eval]
    | right v => simpa [template,vertex,eval] using ok v

theorem incomparable (K : Pair rank) {c d : Fin n → Fin k} :
    Included (inst (template rank c)) (inst (template rank d)) ↔ c = d := by
  constructor
  · intro sub
    funext v
    by_cases same : d v = c v
    · exact same.symm
    let ρ := fun j => if j = c v then K.light else K.dark
    have eq := (copies d _).mp (sub _ (read_inst (template rank c) ρ)) v
    exact (K.different (by simpa [read,eval,ρ,same] using eq)).elim
  · rintro rfl
    exact fun _ => id

theorem colour_solution (K : Pair rank) (out : ∀ v, ¬U (vertex k v)) {c : Fin n → Fin k}
    (proper : Proper G c) :
    Solution U (K.D G k) (K.C k n) (inst (template rank c)) :=
  (solution_iff _ _ _ _ K.alphabet).mpr
    ⟨⟨_,_,template_fresh out c,rfl⟩,K.construct _ proper⟩

/-- Splitting aliases in the palette generalizes any answer to a
    proper colouring. Each vertex keeps one of its original colours. -/
theorem extend (ok : Solution U (K.D G k) (K.C k n) R) :
    (∀ v, ¬U (vertex k v)) ∧
      ∃ c : Fin n → Fin k, Proper G c ∧ Included R (inst (template rank c)) := by
  have out := ((K.prefix_reduction G U).mp ((exists_solution ..).mp ⟨_,ok⟩)).2
  obtain ⟨⟨_,P,_,rfl⟩,good⟩ := (solution_iff _ _ _ _ K.alphabet).mp ok
  obtain ⟨c,proper,eq⟩ := recover good
  refine ⟨out,c,proper,?_⟩
  rintro g ⟨ρ,h⟩
  apply (copies c g).mpr
  intro v
  obtain ⟨p,vert,pal⟩ := eq v
  rw [h,h,vert,pal]

/-- The maximal projected answers are in bijection with the labelled
    proper colourings whenever all vertices are existential. -/
theorem maximal_iff :
    Maximal U (K.D G k) (K.C k n) R ↔
      (∀ v, ¬U (vertex k v)) ∧
        ∃ c : Fin n → Fin k, Proper G c ∧ R = inst (template rank c) := by
  constructor
  · rintro ⟨ok,max⟩
    obtain ⟨out,c,proper,sub⟩ := extend ok
    exact ⟨out,c,proper,(max _ (K.colour_solution out proper) sub).symm⟩
  · rintro ⟨out,c,proper,rfl⟩
    refine ⟨K.colour_solution out proper,?_⟩
    intro T good sub
    obtain ⟨_,d,_,le⟩ := extend good
    obtain rfl : c = d := (K.incomparable).mp (fun g h => le g (sub g h))
    exact le.eq sub

theorem principal_iff :
    Principal U (K.D G k) (K.C k n) R ↔
      (∀ v, ¬U (vertex k v)) ∧
        ∃ c : Fin n → Fin k, Proper G c ∧ R = inst (template rank c) ∧
          ∀ d : Fin n → Fin k, Proper G d → d = c := by
  constructor
  · intro p
    obtain ⟨out,c,proper,rfl⟩ := maximal_iff.mp p.maximal
    exact ⟨out,c,proper,rfl,fun _ hd => K.incomparable.mp (p.2 _ (K.colour_solution out hd))⟩
  · rintro ⟨out,c,proper,rfl,unique⟩
    refine ⟨K.colour_solution out proper,?_⟩
    intro T good
    obtain ⟨_,d,hd,le⟩ := extend good
    rwa [unique d hd] at le

end JCA.Constants.Pair
