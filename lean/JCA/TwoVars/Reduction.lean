import JCA.TwoVars.System

namespace JCA.TwoVars
open Chains TwoRigid
variable {C S : Type}

variable (P : Spec C S) (x : Data C)

theorem unpack (t u : Raw C S) :
    Linked P (pack (pre t)) (pack (post P x u)) ↔
      (∀ i, Linked P t (.leaf (.check i P.accept))) ∧
      (∀ i, Linked P (.leaf (.ok false i)) u) ∧ Linked P t (.fork (dst false x) u) := by
  rw [bundle]
  simp only [pre,post,Links,and_true,Bool.forall_bool,and_assoc]

theorem reduction : (∃ d, (system P x).Solves d) ↔ Aligned P x := by
  constructor
  · rintro ⟨d,h⟩
    have a := (solves P x d).mp h
    obtain ⟨tests,plain,extra⟩ := (unpack P x _ _).mp (show Linked P
      (pack (pre (read P false (d false)))) (pack (post P x (read P true (d false)))) from
      ⟨d true,a⟩)
    obtain ⟨t,lt,yes⟩ := (test_iff P _ _).mp tests
    obtain ⟨u,ru⟩ := (plain_iff P _).mp plain
    rw [lt,ru] at extra
    exact ⟨t,u,yes,(picks_iff P t (.fork x u)).mp extra,
      (picks_iff P t u).mp ⟨d false,lt,ru⟩⟩
  · rintro ⟨t,u,yes,l,r⟩
    obtain ⟨a,la,ra⟩ := (picks_iff P t u).mpr r
    obtain ⟨b,lb,rb⟩ := (unpack P x (src t) (dst false u)).mpr
      ⟨(test_iff ..).mpr ⟨t,rfl,yes⟩,(plain_iff ..).mpr ⟨u,rfl⟩,
        (picks_iff P t (.fork x u)).mpr l⟩
    let d : Bool → Raw C S := fun v => if v then b else a
    refine ⟨d,(solves P x d).mpr ?_⟩
    simp only [d,if_false,if_true,Bool.false_eq_true,la,ra,lb,rb,and_self]

open Stacks StackLog
variable {Q A : Type} [DecidableEq A] (M : List (Edge Q A)) (qs : Binary.Cover Q)
    (as : Binary.Cover A) (s z : Config Q A)

def pair := system (spec M z qs as) (paint M 0 (record M s))

theorem reach : (∃ d, (pair M qs as s z).Solves d) ↔ Stacks.Run M s z :=
  (reduction ..).trans (aligned ..)

end JCA.TwoVars
