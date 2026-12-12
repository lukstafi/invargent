import JCA.Restricted.Marker

namespace JCA.Restricted.Separate
open Binary Binary.Problem Binary.Signature Pattern Branching Programs
open Tagged (old key tag key_inj tag_eval old_eq)

variable {G I H X : Type} {L : Layout (G ⊕ I)} {R : Problem L H}
    [DecidableEq H] [DecidableEq I] (E : R.Index)

local notation "P" => program E
local notation "B" => Tagged.pad P
local notation "F" => Padding.pad B
local notation "D" => Padding.rows B E.D
local notation "C" => Padding.rows B E.C
local notation "Vs" => E.variables.sum bits

def Valid (T : Relation (P).rank (Public R)) :=
  ∀ i, (∃ g, T g ∧ Pre E i g) ∧ ∀ g, T g → Pre E i g → Post E i g

def pull (q : (P).Term X) (g : Public R → (P).Ty) :=
  ∃ θ, tuple P g (Vs).items = q.eval θ

theorem intro_eq (i : Bool) (b : (P).β i → (P).Ty) :
    (P).introIndices i b () = tuple P (readings E i b) (Vs).items :=
  pack_eval P _ _ _

theorem pull_iff (q : Unit → (P).Term X) :
    Accept P q ↔ Valid E (pull E (q ())) := by
  constructor
  · intro ok i
    constructor
    · obtain ⟨_,⟨θ,h⟩,b,e⟩ := (ok i).1
      exact ⟨_,⟨θ,(intro_eq _ _ _).symm.trans ((e ()).symm.trans (h ()))⟩,
        (guard E _ _).mpr ⟨b,rfl⟩⟩
    · rintro g ⟨θ,h⟩ pre
      obtain ⟨b,rfl⟩ := (guard E _ _).mp pre
      exact (use E i b).mp ((ok i).2 _ ⟨θ,fun _ => (intro_eq E i b).trans h⟩ b rfl)
  · intro ok i
    constructor
    · obtain ⟨g,⟨θ,h⟩,pre⟩ := (ok i).1
      obtain ⟨b,rfl⟩ := (guard E _ _).mp pre
      exact ⟨(P).introIndices i b,⟨θ,fun _ => (intro_eq E i b).trans h⟩,b,fun _ => rfl⟩
    · rintro _ ⟨θ,h⟩ b rfl
      exact (use E i b).mpr ((ok i).2 _ ⟨θ,(intro_eq E _ _).symm.trans (h ())⟩
        ((guard E _ _).mpr ⟨b,rfl⟩))

def extract (q : (P).Term X) : Constraint (P).rank (Public R ⊕ X) :=
  [⟨spine P (fun v => hole (.inl v)) (Vs).items, q.sub (fun x => hole (.inr x))⟩]

theorem extract_eq (q : (P).Term X) : projects (extract E q) = pull E q := by
  funext g
  apply propext
  simp only [pull,extract,projects,Holds,List.mem_singleton,forall_eq,
    eval_sub,spine_eval,eval,Sum.elim_inl,Sum.elim_inr]

theorem pack_eq (Q : Public R → (P).Term X) :
    pull E (spine P Q (Vs).items) = inst Q := by
  funext g
  apply propext
  simp only [pull,spine_eval,tuple_inj,inst,funext_iff]

theorem unpack (Γ : InvarGenT.Env) (inv : InvarGenT.Invariant) :
    Core.Inhabits P Tagged.alphabet Γ inv ↔
      ∃ (X : Type) (Q : Public R → (P).Term X), Valid E (inst Q) := by
  rw [← exists_iff]
  constructor
  · rintro ⟨X,q,ok⟩
    rw [pull_iff,← extract_eq] at ok
    obtain ⟨_,sat,_⟩ := (ok false).1
    obtain ⟨Q,pres⟩ := presents_of_sat sat
    rw [pres.eq] at ok
    exact ⟨_,_,ok⟩
  · rintro ⟨X,Q,h⟩
    refine ⟨X,fun _ => spine P Q (Vs).items,?_⟩
    rwa [pull_iff,pack_eq]

end JCA.Restricted.Separate
