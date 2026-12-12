import JCA.Restricted.Tie
import JCA.Branching.Reduction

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

def raise (q : R.Var → (P).Term X) : Public R → (P).Term (Option X)
  | .inl v => (q v).sub (fun x => hole (some x))
  | .inr _ => hole none

theorem forward {q : R.Var → (P).Term X} (ok : Answers D C (inst q)) :
    Valid E (inst (raise E q)) := by
  intro i
  constructor
  · obtain ⟨g,⟨θ,h⟩,sat⟩ := (ok i).1
    let ρ := fun x : Option X => x.elim (marker E i g) θ
    refine ⟨_,⟨ρ,fun _ => rfl⟩,?_⟩
    have old : before E (fun v => (raise E q v).eval ρ) = g := by
      funext v
      rw [before,raise,eval_sub,h]
      rfl
    rw [Pre,old]
    exact ⟨sat,rfl⟩
  · rintro g ⟨ρ,h⟩ ⟨sat,test⟩
    have eq : g (.inr false) = g (.inr true) := (h _).trans (h (.inr true)).symm
    rw [Post,eq,test,diagonal]
    apply (ok i).2 _ _ sat
    refine ⟨fun x => ρ (some x),fun v => ?_⟩
    rw [before,h,raise,eval_sub]
    rfl

theorem transfer (Γ : InvarGenT.Env) (inv : InvarGenT.Invariant) :
    Core.Inhabits P Tagged.alphabet Γ inv ↔ HasAnswer E.D E.C := by
  rw [unpack,← (B).reflect_iff E,answers_are_patterns false E.variables.complete]
  constructor
  · rintro ⟨X,Q,h⟩
    exact ⟨_,_,reflect h⟩
  · rintro ⟨X,q,h⟩
    exact ⟨_,_,forward E h⟩

variable {J Z : Type} [DecidableEq J] [DecidableEq Z] [DecidableEq X]
    (M : Chains.System J Z X)

def compile := program M.compile

/-- Even if K has just one result index and each U parameter occurs
    in only one index, live typability captures ground-hypothesis SREU. -/
theorem reduction (Γ : InvarGenT.Env) (inv : InvarGenT.Invariant) :
    NoCross (compile M) ∧ (compile M).rank .tag = 1 ∧
      (Core.Inhabits (compile M) Tagged.alphabet Γ inv ↔ ∃ d, M.Solves d) :=
  ⟨separate _,unary _,(transfer _ Γ inv).trans M.reduction⟩

def instanceOf (x : X) (w : Chains.Data Z) :=
  program (Fixed.Pin.pin M x w).compile

theorem pinned (x : X) (w : Chains.Data Z) (Γ : InvarGenT.Env) (inv : InvarGenT.Invariant) :
    NoCross (instanceOf M x w) ∧ (instanceOf M x w).rank .tag = 1 ∧
      (Core.Inhabits (instanceOf M x w) Tagged.alphabet Γ inv ↔ ∃ d, M.Solves d ∧ d x = w) :=
  ⟨separate _,unary _,(transfer _ Γ inv).trans
    ((Fixed.Pin.pin M x w).reduction.trans (exists_congr (Fixed.Pin.solves M x w)))⟩

end JCA.Restricted.Separate
