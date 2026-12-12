import JCA.Constants.MaximalColours
import JCA.Constants.Minimal

namespace JCA.Constants.Pair
open Pattern Colouring

variable {S : Type} {rank : S → Nat} {n m k : Nat}
    {U : Names k n → Prop}

def canonical (rank : S → Nat) (c : Fin n → Fin k) :
    Names k n → Pattern rank (Names k n) :=
  Fin.addCases (motive := fun _ => Pattern rank (Names k n))
    (fun i => hole (palette n i)) (fun v => hole (palette n (c v)))

@[simp] theorem at_palette (c : Fin n → Fin k) (i) :
    canonical rank c (palette n i) = hole (palette n i) := Fin.addCases_left _

@[simp] theorem at_vertex (c : Fin n → Fin k) (v) :
    canonical rank c (vertex k v) = hole (palette n (c v)) := Fin.addCases_right _

theorem canonical_ok (out : ∀ v, ¬U (vertex k v)) (c : Fin n → Fin k) :
    Canonical U (canonical rank c) := by
  constructor
  · intro j
    cases j using Fin.addCases with
    | left i => exact fun _ => at_palette c i
    | right v => exact fun h => (out v h).elim
  · intro j x e
    cases j using Fin.addCases with
    | left i =>
      obtain rfl := hole.inj (e.symm.trans (at_palette c i))
      exact ⟨Fin.le_refl _,at_palette ..⟩
    | right v =>
      obtain rfl := hole.inj (e.symm.trans (at_vertex c v))
      exact ⟨Fin.le_of_lt (palette_before _ _),at_palette ..⟩

theorem canonical_exact (c : Fin n → Fin k) :
    inst (canonical rank c) = inst (template rank c) := by
  funext g
  apply propext
  rw [copies]
  constructor
  · rintro ⟨ρ,eq⟩ v
    rw [eq,eq,at_vertex,at_palette]
  · intro h
    refine ⟨g,?_⟩
    intro i
    cases i using Fin.addCases with
    | left i => simp [canonical,palette,eval]
    | right v => simpa [canonical,vertex,eval] using h v

theorem split_names :
    indices (k+n) = List.ofFn (palette n (k:=k)) ++ List.ofFn (vertex k (n:=n)) := by
  apply List.ext_getElem
  · simp
  intro i hi _
  by_cases small : i < k
  · rw [List.getElem_append_left (by simpa)]
    simp [indices,palette]
  · rw [List.getElem_append_right (by simp; omega)]
    simp [indices,vertex,Fin.ext_iff]
    omega

theorem canonical_length (c : Fin n → Fin k) :
    (emit (canonical rank c)).length = n := by
  let f := fun i => !self i (canonical rank c i)
  have pal : (List.ofFn (palette n (k:=k))).filter f = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro j mem
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp mem
    simp [f,self]
  have vert : (List.ofFn (vertex k (n:=n))).filter f = List.ofFn (vertex k (n:=n)) := by
    apply List.filter_eq_self.mpr
    intro j mem
    obtain ⟨v,rfl⟩ := List.mem_ofFn.mp mem
    have ne := Fin.ne_of_lt (palette_before (c v) v)
    simp [f,self,Ne.symm ne]
  rw [emit_length,constrained,split_names,List.filter_append,pal,vert,List.nil_append,
    List.length_ofFn]

variable {K : Pair rank} {G : Graph n m} (only : ∀ s, rank s = 0)

include only

/-- Every answer to the reduction needs at least one equation per
    vertex, even with arbitrarily many auxiliary variables. -/
theorem required {B : Type} {E : Constraint rank (Names k n ⊕ B)}
    (ok : Answers (K.D G k) (K.C k n) (projects E)) : n ≤ E.length := by
  have sol := (plain_solution _ _ _ K.alphabet .vertices).mpr ⟨⟨_,E,rfl⟩,ok⟩
  obtain ⟨out,c,_,sub⟩ := extend sol
  obtain ⟨_,sat,_⟩ := (ok .vertices).1
  rw [← canonical_exact] at sub
  apply Nat.le_trans (Nat.le_of_eq (canonical_length (rank := rank) c).symm)
  exact emit_minimal _ only K.alphabet (canonical_ok (U := fun _ => False) out c) sat sub

theorem sufficient (out : ∀ v, ¬U (vertex k v)) {c : Fin n → Fin k}
    (proper : Proper G c) (K : Pair rank) :
    let E := emit (canonical rank c)
    Valid U E ∧ Answers (K.D G k) (K.C k n) (projects E) ∧ E.length = n := by
  have can := canonical_ok (rank := rank) out c
  refine ⟨emit_valid _ only K.light can,?_,canonical_length _⟩
  rw [(emit_exact _ only can).eq,canonical_exact]
  exact K.construct G proper

theorem tight (U : Names k n → Prop) :
    HasPrefixAnswer U (K.D G k) (K.C k n) ↔
    ∃ E : Constraint rank (Names k n ⊕ Empty),
      Valid U E ∧ Answers (K.D G k) (K.C k n) (projects E) ∧ E.length = n := by
  constructor
  · intro h
    obtain ⟨⟨_,proper⟩,out⟩ := (K.prefix_reduction G U).mp h
    exact ⟨_,sufficient only out proper K⟩
  · rintro ⟨E,v,a,_⟩
    exact ⟨_,E,v,a⟩

end JCA.Constants.Pair
