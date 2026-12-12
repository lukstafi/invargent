import JCA.Programs.Compile

namespace JCA.Programs.Program

variable {S X : Type} {r : S → Nat} (P : Program r X)

/-- The normal form has a separate fit tuple for each clause.
    αᵢ names the result indices when opening Kᵢ, βᵢ the indices of the
    field w, and γᵢ the instantiation chosen at the call Uᵢ w. -/
inductive Var where
  | arg
  | ret
  | fit (i : Bool) (x : X)
  | alpha (i : Bool) (x : X)
  | beta (i : Bool) (y : P.β i)
  | gamma (i : Bool) (z : P.γ i)

namespace Var
variable {P}

def block : P.Var → Nat
  | .arg | .ret | .fit .. => 0
  | .alpha i _ | .beta i _ => if i then 3 else 1
  | .gamma i _ => if i then 4 else 2

def input : P.Var → Prop
  | .alpha .. | .beta .. => True
  | _ => False

theorem input_later {x : P.Var} (h : input x) : 0 < block x := by
  cases x <;> simp_all [input,block] <;> split <;> decide

theorem copy_earlier (i : Bool) (y : P.β i) (z : P.γ i) :
    block (.beta (P := P) i y) < block (.gamma i z) := by
  cases i <;> simp [block]

end Var

def arm (i : Bool) : List P.Var :=
  P.xs.items.map (.fit i) ++ P.xs.items.map (.alpha i) ++
  (P.beta i).items.map (.beta i) ++ (P.gamma i).items.map (.gamma i)

theorem arm_fit (i : Bool) (x : X) : Var.fit i x ∈ P.arm i := by
  simp [arm,P.xs.complete]

theorem arm_alpha (i : Bool) (x : X) : Var.alpha i x ∈ P.arm i := by
  simp [arm,P.xs.complete]

theorem arm_beta (i : Bool) (y : P.β i) : Var.beta i y ∈ P.arm i := by
  simp [arm,(P.beta i).complete]

theorem arm_gamma (i : Bool) (z : P.γ i) : Var.gamma i z ∈ P.arm i := by
  simp [arm,(P.gamma i).complete]

private theorem arms {i : Bool} {v : P.Var} (h : v ∈ P.arm i) :
    v ∈ (Var.arg :: Var.ret :: (P.arm false ++ P.arm true)) := by
  cases i <;> simp [h]

/-- In order, ∃δ₁δ₂α′₁α′₂ ∀α₁β₁ ∃γ₁ ∀α₂β₂ ∃γ₂. -/
noncomputable def vars : Roster P.Var := by
  let names : List P.Var := .arg :: .ret :: (P.arm false ++ P.arm true)
  have all : ∀ v, v ∈ names := by
    intro v
    cases v with
    | arg => exact .head _
    | ret => exact .tail _ (.head _)
    | fit i x => exact P.arms (P.arm_fit i x)
    | alpha i x => exact P.arms (P.arm_alpha i x)
    | beta i y => exact P.arms (P.arm_beta i y)
    | gamma i z => exact P.arms (P.arm_gamma i z)
  exact (Roster.ofList names all).order Var.block

abbrev Id := P.vars.Id
noncomputable def pos (v : P.Var) := P.vars.key v
noncomputable def name (j : P.Id) := P.vars.items.get j
def univ (j : P.Id) := (P.name j).input

@[simp] theorem name_pos (v : P.Var) : P.name (P.pos v) = v := P.vars.at_key v
@[simp] theorem pos_name (j : P.Id) : P.pos (P.name j) = j := P.vars.key_at j
@[simp] theorem univ_pos (v : P.Var) : P.univ (P.pos v) ↔ v.input := by simp [univ]

theorem before {v w : P.Var} (lt : v.block < w.block) : P.pos v < P.pos w := by
  unfold pos vars
  exact Roster.earlier _ _ lt

theorem fit_before (i : Bool) (x : X) (j : P.Id) (u : P.univ j) :
    P.pos (.fit i x) < j := by
  have lt : P.pos (.fit i x) < P.pos (P.name j) := P.before (Var.input_later u)
  rwa [pos_name] at lt

end JCA.Programs.Program
