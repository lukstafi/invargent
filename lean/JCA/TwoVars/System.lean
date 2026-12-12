import JCA.Counter.Reduction
import JCA.TwoVars.Bundle
import JCA.TwoVars.Choice
import JCA.TwoVars.Twins
import JCA.TwoVars.Rules
import JCA.TwoVars.Complete

namespace JCA.TwoVars
open Chains TwoRigid
variable {C S : Type}

abbrev Term2 (C S : Type) := Term (Symbol C S) Bool
def a : Term2 C S := .leaf (.inr false)
def output : Term2 C S := .leaf (.inr true)

def left : List (Term2 C S) :=
  [a,a,.leaf (.inl (.ok false false)),.leaf (.inl (.ok false true)),a]

variable (P : Spec C S) (x : Data C)

def right : List (Term2 C S) :=
  [.leaf (.inl (.check false P.accept)),.leaf (.inl (.check true P.accept)),a,a,
    .fork (TreeTest.literal (dst false x)) a]

/-- Two rigid goals on the same two variables. Only the last
    component of the second goal contains the input x. -/
def system : Chains.System Bool (Symbol C S) Bool where
  goals := Counter.pair
  variables := Counter.pair
  constants := P.symbols
  base := .guard
  rules := rules P
  lhs _ := output
  rhs b := expr (if b then right P x else left)

def pre (t : Raw C S) : List (Raw C S) :=
  [t,t,.leaf (.ok false false),.leaf (.ok false true),t]

def post (u : Raw C S) : List (Raw C S) :=
  [.leaf (.check false P.accept),.leaf (.check true P.accept),u,u,.fork (dst false x) u]

theorem read_pre (d : Bool → Raw C S) :
    read P false (value d ((system P x).rhs false)) = pack (pre (read P false (d false))) :=
  read_pack P false d left

theorem read_post (d : Bool → Raw C S) :
    read P true (value d ((system P x).rhs true)) = pack (post P x (read P true (d false))) := by
  change read P true (value d (expr (right P x))) = _
  rw [read_pack]
  have eq :
      read P true (value d (.fork (TreeTest.literal (dst false x)) a)) =
        .fork (dst false x) (read P true (d false)) := by
    rw [value,TreeTest.value_literal,read_fork,read_dst]
    cases x <;> rfl
  simp only [right,List.map_cons,List.map_nil,eq]
  rfl

theorem solves (d : Bool → Raw C S) :
    (system P x).Solves d ↔
      read P false (d true) = pack (pre (read P false (d false))) ∧
      read P true (d true) = pack (post P x (read P true (d false))) := by
  unfold Chains.System.Solves
  change (∀ b, Equates (rules P b) (d true) (value d ((system P x).rhs b))) ↔ _
  simp only [equates_iff,Bool.forall_bool,read_pre,read_post]

end JCA.TwoVars
