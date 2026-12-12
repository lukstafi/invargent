import JCA.LocalSlots.Wire

namespace JCA.LocalSlots
open Programs Pattern Branching

variable {X Y H Z : Type}

def Form {T : Type} {k : T → Nat} (q : X → Pattern k H)
    (K : X → Pattern k Y) (U : Y → Pattern k Z) :=
  (∃ g, inst q g ∧ inst K g) ∧
    ∀ g, inst q g → ∀ b, g = (fun x => (K x).eval b) → inst U b

namespace Old
open Programs Pattern Branching

variable {S T B G : Type} {r : S → Nat} {k : T → Nat}

variable (xs : Roster X) (q : X → Pattern r H) (K : X → Pattern r B)

def equations : Constraint r (H ⊕ B) :=
  xs.items.map fun x => ⟨(q x).sub (fun z => hole (.inl z)), (K x).sub (fun y => hole (.inr y))⟩

theorem equations_iff (η : H ⊕ B → Tree r) :
    Holds (equations xs q K) η ↔
      ∀ x, (q x).eval (fun z => η (.inl z)) = (K x).eval (fun y => η (.inr y)) := by
  simp [equations,Holds,xs.complete,eval_sub,eval]

theorem translated (F : Frames r k) (η : H ⊕ B → Tree k) :
    Holds (F.translate (equations xs q K)) η ↔ ∀ x,
      (F.term (q x)).eval (fun z => η (.inl z)) = (F.term (K x)).eval (fun y => η (.inr y)) := by
  simp [equations,Frames.translate,Holds,xs.complete,Frames.eqn,← Frames.sub_term,eval_sub,
    Frames.term,eval]

variable (U : B → Pattern r G)

include xs in
theorem forward (bs : Roster B) (A : Alphabet r) (F : Frames r k)
    (keep : F.Keeps) (ok : Form q K U) :
    Form (fun x => F.term (q x)) (fun x => F.term (K x)) (fun y => F.term (U y)) := by
  classical
  obtain ⟨_,⟨θ,e⟩,b,h⟩ := ok.1
  have sat := (equations_iff xs q K (Sum.elim θ b)).mpr (fun x => (e x).symm.trans (h x))
  obtain ⟨ps,run,_⟩ := guided _ sat _ (covered _)
  constructor
  · have eq := (translated xs q K F _).mp (F.holds sat)
    exact ⟨_,⟨_,fun _ => rfl⟩,⟨_,eq⟩⟩
  · rintro g ⟨μ,e⟩ d rfl
    let V := fun y => compose ps (.inr y)
    have all : Maximal.Above (inst (Restricted.tuple bs U)) (inst (Restricted.tuple bs V)) := by
      rintro g ⟨ρ,test⟩
      have eq := (equations_iff xs q K _).mp (run.mgu.unifies.instances ρ)
      obtain ⟨c,k⟩ := ok.2 _ ⟨_,fun _ => rfl⟩ _ (funext eq)
      exact ⟨c,fun j => (test j).trans (k _)⟩
    obtain ⟨σ,sub⟩ := (Maximal.match_iff A _ _).mp all
    let η := Sum.elim μ d
    have pre := (translated xs q K F η).mpr (fun x => (e x).symm)
    have fixed := F.fixed keep run pre
    refine ⟨fun z => (F.term (σ z)).eval η,fun y => ?_⟩
    have eq := sub (bs.key y)
    simp only [Restricted.tuple,bs.at_key,V] at eq
    rw [← eval_sub,Frames.sub_term,eq]
    exact (fixed (.inr y)).symm

end Old
end JCA.LocalSlots
