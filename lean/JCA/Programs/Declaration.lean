import JCA.Programs.Residual

namespace JCA.Programs
open Pattern Branching

variable {S X Y : Type} {r : S → Nat}

inductive Symbol (S : Type)
  | original (s : S)
  | tag
  | field (row : Bool)
  | result
  | arrow

/-- The two clauses have the fixed bodies Kᵢ w → Uᵢ w. The declaration
    of Kᵢ carries the result indices of T. The declaration of Uᵢ carries
    the required indices of Eᵢ. Constructor indices use only old symbols. -/
structure Program (r : S → Nat) (X : Type) where
  xs : Roster X
  β : Bool → Type
  γ : Bool → Type
  beta : ∀ i, Roster (β i)
  gamma : ∀ i, Roster (γ i)
  K : ∀ i, X → Pattern r (β i)
  U : ∀ i, β i → Pattern r (γ i)

namespace Program
variable (P : Program r X)

def rank : Symbol S → Nat
  | .original s => r s
  | .tag => P.xs.items.length
  | .field i => (P.beta i).items.length
  | .result => 0
  | .arrow => 2

abbrev Ty := Tree P.rank
abbrev Term (Y : Type) := Pattern P.rank Y
abbrev Indices := X → P.Ty

def extend : Frames r P.rank where
  frame s := .node (.original s) (fun i => .hole i)

theorem keeps : P.extend.Keeps := fun _ i => ⟨i,rfl⟩

def embed (D : Bool → Constraint r X) (i : Bool) := P.extend.translate (D i)

def tag (g : X → P.Term Y) : P.Term Y :=
  node .tag (fun j => g (P.xs.items.get j))

def field (i : Bool) (g : P.β i → P.Term Y) : P.Term Y :=
  node (.field i) (fun j => g ((P.beta i).items.get j))

def result : P.Term Y := node .result (fun j => nomatch j)

def T (g : P.Indices) : P.Ty := .node .tag (fun j => g (P.xs.items.get j))
def E (i : Bool) (g : P.β i → P.Ty) : P.Ty :=
  .node (.field i) (fun j => g ((P.beta i).items.get j))
def R : P.Ty := .node .result (fun j => nomatch j)
def arrow (x y : P.Ty) : P.Ty := .node .arrow (fun j => if j.val = 0 then x else y)

def alphabet : Alphabet P.rank := ⟨P.R,.tag,.result,by intro h; cases h⟩

@[simp] theorem tag_eval (g : X → P.Term Y) (θ : Y → P.Ty) :
    (P.tag g).eval θ = P.T (fun x => (g x).eval θ) := rfl

@[simp] theorem field_eval (i : Bool) (g : P.β i → P.Term Y) (θ : Y → P.Ty) :
    (P.field i g).eval θ = P.E i (fun x => (g x).eval θ) := rfl

@[simp] theorem result_eval (θ : Y → P.Ty) : P.result.eval θ = P.R := by
  rw [result,eval,R]
  congr 1; funext i; exact nomatch i

@[simp] theorem T_inj {g h : P.Indices} : P.T g = P.T h ↔ g = h := by
  constructor
  · intro eq
    funext x
    have e := congrFun (eq_of_heq (Tree.node.inj eq).2) (P.xs.key x)
    simpa only [Roster.at_key] using e
  · exact congrArg _

@[simp] theorem E_inj {i : Bool} {g h : P.β i → P.Ty} : P.E i g = P.E i h ↔ g = h := by
  constructor
  · intro eq
    funext x
    have e := congrFun (eq_of_heq (Tree.node.inj eq).2) ((P.beta i).key x)
    simpa only [Roster.at_key] using e
  · exact congrArg _

def introIndices (i : Bool) (b : P.β i → P.Ty) (x : X) : P.Ty :=
  (P.extend.term (P.K i x)).eval b

def useIndices (i : Bool) (c : P.γ i → P.Ty) (y : P.β i) : P.Ty :=
  (P.extend.term (P.U i y)).eval c

/-- The two arrows in the constructor environment, at chosen ground
    instances of their respective quantifiers. -/
def introType (i : Bool) (b : P.β i → P.Ty) :=
  P.arrow (P.E i b) (P.T (P.introIndices i b))

def useType (i : Bool) (c : P.γ i → P.Ty) :=
  P.arrow (P.E i (P.useIndices i c)) P.R

end Program
end JCA.Programs
