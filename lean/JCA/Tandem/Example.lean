import JCA.Tandem.Shape
import JCA.Presentation

namespace JCA.Tandem
open Words Pattern
variable {S : Type} {rank : S → Nat} {n : Nat}
    (s : Signature rank) (w : Fin n → List (Letter rank))

def point (v : Fin n → Tree rank) := layout (fun i => applyWord (w i) s.base) v
  (fun i => applyWord (w i) (v i))

theorem points (v) : family s w (point s w v) := by
  simp [family,point]

theorem all_points (g) : family s w g ↔ ∃ v, g = point s w v := by
  refine ⟨fun ok => ⟨fun i => g (h i),?_⟩,?_⟩
  · funext k
    rcases places k with ⟨i,rfl⟩ | ⟨i,rfl⟩ | ⟨i,rfl⟩ <;>
      simp [point,(ok i).1,(ok i).2]
  · rintro ⟨v,rfl⟩
    exact points s w v

def Fits (e : Constraint rank (Place n)) := ∃ v, Holds e (point s w v)

theorem example_iff (e : Constraint rank (Place n)) :
    Answers (D e) (C s n) (family s w) ↔ Fits s w e := by
  constructor
  · intro ok
    obtain ⟨g,m,hg⟩ := (ok true).1
    obtain ⟨v,rfl⟩ := (all_points s w g).mp m
    exact ⟨v,hg⟩
  · rintro ⟨v,ok⟩ b
    cases b with
    | true => exact ⟨⟨_,points s w v,ok⟩,by simp [C,Holds]⟩
    | false =>
      refine ⟨⟨_,points s w (fun _ => s.base),(demand_iff _).mpr ?_⟩,?_⟩
      · simp [point]
      · intro g val prem
        refine (result_iff _ _).mpr (fun i => left_cancel (w i) ?_)
        rw [← (val i).2,(demand_iff _).mp prem,(val i).1]

def alphabet : Alphabet rank := ⟨s.base,s.a,s.g.val,s.diff⟩

def Solution (e : Constraint rank (Place n)) (R : Relation rank (Place n)) :=
  (∃ (B : Type) (E : Constraint rank (Place n ⊕ B)), Valid input E ∧ projects E = R) ∧
  Answers (D e) (C s n) R

theorem solution {e} (ok : Fits s w e) : Solution s e (family s w) := by
  refine ⟨⟨_,_,presentation_valid _ _ (fresh s w),?_⟩,(example_iff ..).mpr ok⟩
  rw [(presentation_exact _ _).eq,realize s w (p := id) (fun _ _ h => h)]

variable (mono : Monadic.Mono rank) (e : Constraint rank (Place n))
include mono

theorem classify (R) : Solution s e R ↔ ∃ u, Fits s u e ∧ R = family s u := by
  constructor
  · rintro ⟨⟨B,E,legal,rfl⟩,ok⟩
    obtain ⟨_,sat,_⟩ := (ok false).1
    obtain ⟨P,pres⟩ := presents_of_sat sat
    have test := presentation_criterion input P (alphabet s)
    have scope := test.2.mp (test.1.mp ⟨_,_,pres,legal⟩)
    rw [pres.eq] at ok ⊢
    obtain ⟨u,p,inj,rfl⟩ := canonical s mono scope ok
    rw [realize s u inj] at ok ⊢
    exact ⟨u,(example_iff ..).mp ok,rfl⟩
  · rintro ⟨u,m,rfl⟩
    exact solution s u m

theorem exact :
    HasPrefixAnswer input (D e) (C s n) ↔ ∃ u, Fits s u e := by
  constructor
  · rintro ⟨B,E,v,ok⟩
    obtain ⟨u,m,_⟩ := (classify s mono e _).mp ⟨⟨_,E,v,rfl⟩,ok⟩
    exact ⟨_,m⟩
  · rintro ⟨u,m⟩
    obtain ⟨⟨B,E,v,eq⟩,ok⟩ := solution s u m
    exact ⟨B,E,v,by rwa [eq]⟩

theorem disjoint {R T} (a : Solution s e R) (b : Solution s e T)
    {g} (v : R g) (w : T g) : R = T := by
  obtain ⟨u,_,rfl⟩ := (classify s mono e R).mp a
  obtain ⟨t,_,rfl⟩ := (classify s mono e T).mp b
  have eq : u = t := funext fun i => right_cancel s.base ((v i).1.symm.trans (w i).1)
  rw [eq]

end JCA.Tandem
