import JCA.Restricted.Sound

namespace JCA.Restricted.Wide
open Programs Programs.Fixed Binary Binary.Signature Pattern

variable {I C X : Type}

def context : Context X → Term (Option X)
  | .here => hole none
  | .left p u => Context.fork (context p) ((embed u).sub (fun x => hole (some x)))
  | .right u p => Context.fork ((embed u).sub (fun x => hole (some x))) (context p)

theorem filled (p : Context X) (a : T) :
    (context p).sub (fun z => z.elim (lift a) hole) = p.write a := by
  induction p with
  | here => rfl
  | left p u ih | right u p ih =>
    rw [context,Context.write,Context.fork,sub,Context.fork]
    congr 1; funext j
    split
    all_goals first | exact ih | rw [sub_sub]; exact sub_id _

variable [DecidableEq I] [DecidableEq C] [DecidableEq X]
  (M : Chains.System I C X) (x : X)

def baseWord : Chains.Data C := .leaf M.base

/-- The path to the single varying ground subtree becomes a path
    to the variable naming its root. -/
def template : Template (Option I × X) Chains.Goal := fun i y =>
  if i = false ∧ y = Pin.blank then context (Pin.path M)
  else ((Pin.matchOf M x (baseWord M)).U i y).sub (fun h => hole (some h))

def instanceOf (w : Chains.Data C) :=
  program (Pin.E M x) (template M x) (Pin.word M w)

theorem fits (w : Chains.Data C) :
    Fits ((Pin.pin M x (baseWord M)).target none) (Pin.left M x w)
      (template M x) (Pin.word M w) := by
  intro i y
  change _ = (Pin.matchOf M x w).U i y
  rw [template]
  split
  · rename_i h
    obtain ⟨rfl,rfl⟩ := h
    rw [filled,Pin.at_blank]
  · rename_i h
    have diff : i ≠ false ∨ y ≠ Pin.blank := by
      by_cases e : i = false
      · exact .inr fun eq => h ⟨e,eq⟩
      · exact .inl e
    rw [Pin.U_fixed M x (baseWord M) w i y diff,sub_sub]
    exact sub_id _

theorem instance_iff (w : Chains.Data C) (Γ : InvarGenT.Env) (inv : InvarGenT.Invariant) :
    Core.Inhabits (instanceOf M x w) Grid.alphabet Γ inv ↔ ∃ d, M.Solves d ∧ d x = w :=
  (reduction _ _ _ _ (fits M x w) (Chains.atom none M.base) Γ inv).trans
    (((Pin.pin M x w).chains none).trans (exists_congr (Pin.solves M x w)))

end JCA.Restricted.Wide
