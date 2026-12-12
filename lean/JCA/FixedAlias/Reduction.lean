import JCA.FixedAlias.Invariant

namespace JCA.FixedAlias
open Chains TwoRigid TwoVars.ShortLean
open TinyRigid (Bin Query)
variable {C S : Type} (P : Spec C S)

variable [DecidableEq C] [DecidableEq S]

theorem reduction (h w : Raw C S) :
    Query (table P) (code P h) (code P w) ↔ Query (rules P) h w := by
  constructor
  · rintro ⟨x,y,h,k⟩
    have l := (reflect P (b := false) h).2
    have r := (reflect P (b := true) k).2
    rw [duplicate] at l
    rw [prepend,prepend] at r
    exact ⟨_,_,l,r⟩
  · rintro ⟨x,y,h,k⟩
    exact ⟨code P x,code P y,forward P h,forward P k⟩

open Turing Turing.Diagonal
variable {Q A : Type} [DecidableEq Q] [DecidableEq A]
    (M : Machine Q A) (qs : Binary.Cover Q) (as : Binary.Cover A)

def header := code (TinyRigid.P M qs as) (TinyRigid.accept M qs as)
def input (w : List A) := code (TinyRigid.P M qs as) (TinyRigid.raw M qs as w)
def hypotheses := table (TinyRigid.P M qs as)

/-- The entire first rigid equation, including its unique hypothesis,
    is independent of the machine. Only one ground argument in the
    second goal depends on the word. -/
theorem halting (w : List A) :
    Query (hypotheses M qs as) (header M qs as) (input M qs as w) ↔ M.Halts w := by
  unfold hypotheses header input
  rw [reduction,← TinyRigid.query_iff (TinyRigid.P M qs as).symbols .guard]
  exact TwoVars.ShortLean.halting M qs as w

def target (w : List A) : RigidCode.Instance :=
  TinyRigid.system ⟨[()],fun _ => .head _⟩ () (hypotheses M qs as)
    (header M qs as) (input M qs as w)

theorem form (w : List A) :
    let R := target M qs as w
    R.rules false = [(.fork (.fork a a) a,a)] ∧
    R.rules true = hypotheses M qs as true ∧ (∀ i, R.lhs i = TinyRigid.Yv) ∧
    R.rhs false = .fork TinyRigid.Xv TinyRigid.Xv ∧
    R.rhs true = .fork (TreeTest.literal (header M qs as))
      (.fork (TreeTest.literal (input M qs as w)) TinyRigid.Xv) :=
  ⟨rfl,rfl,fun _ => rfl,rfl,rfl⟩

theorem target_iff (w : List A) :
    (∃ d, (target M qs as w).Solves d) ↔ M.Halts w :=
  (TinyRigid.query_iff ..).trans (halting M qs as w)

def make (p : Program) : RigidCode.Instance :=
  target p.machine p.statesCover p.alphabet (p.word p.encode)

theorem self_iff (p : Program) : RigidCode.Yes (make p) ↔ p.Self :=
  target_iff p.machine p.statesCover p.alphabet _

theorem no_decider : ¬ ∃ d : Decider, d.Decides make RigidCode.Yes :=
  Diagonal.no_decider make RigidCode.Yes self_iff

theorem no_negative : ¬ ∃ r : Program, r.Recognizes make (fun i => ¬ RigidCode.Yes i) :=
  Diagonal.no_complement make RigidCode.Yes self_iff

end JCA.FixedAlias
