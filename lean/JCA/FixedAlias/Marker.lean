import JCA.FixedAlias.Reduction

namespace JCA.FixedAlias
open Chains TwoRigid TwoVars.ShortLean
open TinyRigid (Bin Query)
variable {C S : Type} (P : Spec C S)

abbrev markH : Raw C S := .leaf .guard
abbrev markW : Raw C S := .leaf (.ok false false)

def K : Bin := .fork (index 0) a
def G : Bin := .fork (index 1) a

/-- Interpret the two unused markers as arbitrary ground trees. -/
def assign (h w : Raw C S) : Raw C S → Raw C S
  | .leaf .guard => h
  | .leaf (.ok false false) => w
  | .leaf s => .leaf s
  | .fork l r => .fork (assign h w l) (assign h w r)

variable (h w : Raw C S)

theorem outputs (t : Data C) : assign h w (dst false t) = dst false t := by
  induction t with
  | leaf => rfl
  | fork l r ih jh =>
    change Data.fork (assign h w (dst false l)) (assign h w (dst false r)) = _
    rw [ih,jh]; rfl

theorem unchanged (b : Bool) (e : Hyp (Symbol C S)) (m : e ∈ rules P b) :
    assign h w e.1 = e.1 ∧ assign h w e.2 = e.2 := by
  cases b
  · obtain ⟨c,i,rfl⟩ := (left_rules P _).mp m
    exact ⟨rfl,rfl⟩
  · rcases (right_rules P _).mp m with ⟨c,rfl|⟨i,rfl⟩⟩|⟨s,t,rfl⟩
    · exact ⟨rfl,rfl⟩
    · exact ⟨rfl,outputs ..⟩
    · exact ⟨rfl,rfl⟩

theorem preserve (b : Bool) {s t : Raw C S} (m : Equates (rules P b) s t) :
    Equates (rules P b) (assign h w s) (assign h w t) := by
  induction m with
  | refl => exact .refl _
  | hyp e mem =>
    have u := unchanged P h w b e mem
    rw [u.1,u.2]
    exact .hyp e mem
  | symm _ ih => exact .symm ih
  | trans _ _ l r => exact .trans l r
  | fork _ _ l r => exact .fork l r

variable [DecidableEq C] [DecidableEq S]

theorem mark_header : code P markH = K := rfl
theorem mark_input : code P markW = G := rfl

def move : Bool → List (Hyp Unit)
  | false => [aliasRule]
  | true => (G,code P w) :: (K,code P h) :: table P true

theorem more {s t : Bin} (m : Equates (table P true) s t) :
    Equates (move P h w true) s t := by
  induction m with
  | refl => exact .refl _
  | hyp e mem => exact .hyp e (.tail _ (.tail _ mem))
  | symm _ ih => exact .symm ih
  | trans _ _ l r => exact .trans l r
  | fork _ _ l r => exact .fork l r

end JCA.FixedAlias
