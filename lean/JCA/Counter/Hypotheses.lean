import JCA.Counter.Complete
import JCA.TreeTest.Test

namespace JCA.Counter
variable {S : Type}

open Chains
variable (M : List (Edge S)) (ss : Binary.Cover S) (z : Config S) (b : Bool)

/-- Each marked leaf stands for a fixed ground term in each view.
    All right sides are unmarked. -/
def rules : List (Hyp (Token M)) :=
  (tokens M ss).items.map fun a => (.leaf a,image M z b a)

theorem read_sound {s t : Log M} (h : Equates (rules M ss z b) s t) :
    read M z b s = read M z b t := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh
  | fork _ _ ih jh => rw [read,read,ih,jh]
  | hyp e mem =>
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp mem
    exact (plain_image M z b a z b).symm

theorem convert (t : Log M) : Equates (rules M ss z b) t (read M z b t) := by
  induction t with
  | leaf a =>
    exact .hyp (.leaf a,image M z b a)
      (List.mem_map.mpr ⟨a,(tokens M ss).complete _,rfl⟩)
  | fork _ _ ih jh => exact .fork ih jh

theorem conversion (s t : Log M) :
    Equates (rules M ss z b) s t ↔ read M z b s = read M z b t := by
  refine ⟨read_sound M ss z b,fun h => ?_⟩
  have e := convert M ss z b s
  rw [h] at e
  exact .trans e (.symm (convert M ss z b t))

def literal : Log M → Term (Token M) Bool
  | .leaf a => .leaf (.inl a)
  | .fork s t => .fork (literal s) (literal t)

theorem value_literal (d : Bool → Log M) (t : Log M) :
    value d (literal M t) = t := by
  induction t <;> simp_all [literal,value]

def projection (x : Config S) : TreeTest.Goal (Token M) Bool where
  rules := rules M ss z b
  lhs := .leaf (.inr false)
  rhs := if b then .leaf (.inr true) else .fork (literal M (record M x)) (.leaf (.inr true))

theorem projection_iff (x : Config S) (d : Bool → Log M) :
    (projection M ss z b x).Holds d ↔ read M z b (d false) =
      if b then read M z b (d true) else .fork (record M x) (read M z b (d true)) := by
  cases b <;> simp [TreeTest.Goal.Holds,projection,conversion,value,value_literal,read,
    plain_record M x z]

end JCA.Counter
