import JCA.Designated.Inputs

namespace JCA.Designated
open Pattern Certificate Decision

variable {S : Type} {rank : S → Nat} {n : Nat}
    (U K : Mask n) (order : Comparison n) (T : Mask n) (mode : Rule)
    (D C : System rank n) (pub : Comparison n)

variable [DecidablePred T] [DecidableRel pub]

attribute [local instance] termEq

instance allowedDec [DecidableEq S] (σ : Bodies rank n) : Decidable (Allowed T pub σ) :=
  decidable_of_iff
    ((∀ i, ¬ T i → σ i = hole i) ∧ ∀ i, T i → ∀ j ∈ (σ i).vars, pub i j)
    (by simp only [Allowed,mem_vars])

variable [DecidableEq S] [DecidablePred K] [DecidableRel order] [DecidablePred U]

def jointTest (p : System rank n × Bodies rank n) : Bool :=
  let (E,σ) := p
  decide (Allowed T pub σ) &&
    escape U K order mode (embed E) &&
    ordinary [()] (fun _ => D) (fun _ => C) (embed E) &&
    valid U (embed (E.map (Eqn.map σ))) &&
    (unify ((E ++ D).map (Eqn.map σ))).isSome

theorem jointTest_iff (A : Alphabet rank) (E : System rank n) (σ : Bodies rank n) :
    jointTest U K order T mode D C pub (E,σ) ↔ Joint U K order T mode D C pub E σ := by
  simp only [jointTest,Bool.and_eq_true,decide_eq_true_eq,escape_iff U K order A,
    ordinary_iff A [()] (fun _ => .head _),embed_projects,Answers,valid_iff U A,
    original_iff,unify_iff A.base]
  constructor
  · rintro ⟨⟨⟨⟨a,s⟩,r⟩,v⟩,h⟩
    exact ⟨s,a,v,h,(r ()).2⟩
  · intro h
    obtain ⟨γ,e,d⟩ := joint_active h
    exact ⟨⟨⟨⟨h.allowed,h.escape⟩,fun _ => ⟨⟨_,e,d⟩,h.relevance⟩⟩,h.validity⟩,h.active⟩

variable (letters : List S)

def jointSearch : Option (System rank n × Bodies rank n) :=
  let k := limit n (written D C).nodes.length
  let subs := tuples n (fun _ => terms rank letters (names n) k)
  ((systems rank n letters k).flatMap (fun E => subs.map (Prod.mk E))).find?
    (jointTest U K order T mode D C pub)

theorem jointSearch_sound (A : Alphabet rank) {E σ}
    (h : jointSearch U K order T mode D C pub letters = some (E,σ)) :
    Joint U K order T mode D C pub E σ :=
  (jointTest_iff _ _ _ _ _ _ _ _ A E σ).mp (List.find?_some h)

theorem jointSearch_iff (A : Alphabet rank) (all : ∀ s, s ∈ letters) :
    (jointSearch U K order T mode D C pub letters).isSome ↔
      HasJoint U K order T mode D C pub := by
  constructor
  · intro yes
    obtain ⟨⟨E,σ⟩,ok⟩ := Option.isSome_iff_exists.mp yes
    exact ⟨_,_,jointSearch_sound _ _ _ _ _ _ _ _ _ A ok⟩
  · rintro ⟨E,σ,h⟩
    obtain ⟨_,le,ok⟩ := joint_core h
    obtain ⟨F,τ,b,size,result⟩ := joint_small (written D C) A le ok
    rw [Option.isSome_iff_ne_none]
    intro no
    apply List.find?_eq_none.mp no (F,τ) _ ((jointTest_iff _ _ _ _ _ _ _ _ A _ _).mpr result)
    exact List.mem_flatMap.mpr ⟨_,(systems_iff all F _).mpr b,List.mem_map.mpr
      ⟨τ,(mem_tuples _ _).mpr (fun i => (mem_terms all _).mpr
        ⟨size i,fun j _ => mem_names j⟩),rfl⟩⟩

end JCA.Designated
