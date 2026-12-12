import JCA.TwoRigid.FiveSpec
import JCA.TwoRigid.Pack
import JCA.TwoRigid.Rules

namespace JCA.TwoRigid.Five
open Chains
variable {C S X : Type}

def var (n : X) : Expression C S X := .leaf (.inr n)

def frame (x : Data C) (b : Bool) (v : Expression C S X) : Expression C S X :=
  .fork (if b then v else .fork (TreeTest.literal (dst b x)) v) v

theorem value_frame (x : Data C) (b : Bool) (d : X → Raw C S) (v : Expression C S X) :
    value d (frame x b v) = target x b (value d v) := by
  cases b <;> simp [frame,target,value,TreeTest.value_literal]

def compile (P : Spec C S) (xs : Binary.Cover X) (r : Bool → X → Expression C S X) :
    Chains.System Bool (Symbol C S) X where
  goals := ⟨[false,true],by intro b; cases b <;> simp⟩
  constants := P.symbols
  variables := xs
  base := .guard
  rules := P.rules
  lhs _ := pack var xs.items
  rhs side := pack (r side) xs.items

theorem compiled (P : Spec C S) (xs : Binary.Cover X) (r : Bool → X → Expression C S X)
    (d : X → Raw C S) :
    (compile P xs r).Solves d ↔ ∀ side n,
      P.read side (d n) = P.read side (value d (r side n)) := by
  unfold Chains.System.Solves
  apply forall_congr'
  intro side
  change Equates (P.rules side) (value d (pack var xs.items))
    (value d (pack (r side) xs.items)) ↔ _
  rw [P.equates_iff,P.packed]
  exact ⟨fun h i => h i (xs.complete i),fun h i _ => h i⟩

inductive Name
  | check
  | emit (b : Bool)
  | tail (b : Bool)
  deriving DecidableEq

def names : Binary.Cover Name where
  items := [.check,.emit false,.emit true,.tail false,.tail true]
  complete := by rintro (_|(_|_)|(_|_)) <;> simp

variable (P : Spec C S) (x : Data C)

def rhs : Bool → Name → Expression C S Name
  | false, .check | false, .emit _ => var .check
  | false, .tail b => .leaf (.inl (.ok b false))
  | true, .check => .leaf (.inl (.check false P.accept))
  | true, .tail b => var (.tail b)
  | true, .emit b => frame x b (var (.tail b))

def system : Chains.System Bool (Symbol C S) Name := compile P names (rhs P x)

theorem solves (d : Name → Raw C S) : (system P x).Solves d ↔
    Valid P x (d .check) (fun b => d (.emit b)) (fun b => d (.tail b)) := by
  rw [system,compiled]
  constructor
  · intro h
    refine ⟨h true .check,fun b => h false (.tail b),fun b => h false (.emit b),fun b => ?_⟩
    have u := h true (.emit b)
    rw [rhs,value_frame] at u
    exact u
  · intro h side n
    cases side <;> cases n with
    | check => first | exact h.check | rfl
    | tail b => first | exact h.tail b | rfl
    | emit b =>
      first
      | exact h.source b
      | rw [rhs,value_frame]; exact h.image b

theorem reduction : (∃ d, (system P x).Solves d) ↔ P.Fits x := by
  constructor
  · rintro ⟨d,h⟩
    exact extract P x ((solves P x d).mp h)
  · intro h
    obtain ⟨c,e,v,a⟩ := build P x h
    let d : Name → Raw C S
      | .check => c
      | .emit b => e b
      | .tail b => v b
    exact ⟨d,(solves P x d).mpr a⟩

end JCA.TwoRigid.Five
