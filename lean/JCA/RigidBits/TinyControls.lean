import JCA.RigidBits.Controls
import JCA.RigidBits.Languages
import JCA.RigidBits.TinyCost
import JCA.TinyRigid.RuleControls

namespace JCA.RigidBits.Tiny.Controls
open Chains DAG
open RigidBits.Controls (a b x)

def sample (pos : Bool) : Frame := ⟨[],if pos then [(a,b)] else [],a,a⟩

def first : Bits := [false,false,true,true,true,false,true,false,false,true,false]
def last : Bits := [false,true,true,true,false,false,true,false,false,false,true,false]
def yes := first ++ [true,false,false,true,false,false] ++ last
def no := first ++ [false] ++ last
def solution : Bits := [false,true,false,false]

theorem positive_bits : encode (sample true) = yes := rfl
theorem negative_bits : encode (sample false) = no := rfl
theorem cert_bits : cert.pack (a,b) = solution := rfl

theorem positive : Yes yes := by
  rw [← positive_bits,encode_iff]
  exact ⟨a,b,.refl _,.fork (.refl _) (.hyp (a,b) (.head _))⟩

theorem negative : ¬ Yes no := by
  rw [← negative_bits,encode_iff]
  rintro ⟨u,v,h,k⟩
  have h₁ : v = .fork u u := RigidBits.Controls.literal h
  have h₂ : v = .fork a (.fork a u) := RigidBits.Controls.literal k
  obtain ⟨rfl,e⟩ := Data.fork.inj (h₁.symm.trans h₂)
  contradiction

theorem never (k : Nat) : (seek no k).isSome = false :=
  Bool.eq_false_iff.mpr fun h => negative ((search_iff _).mp ⟨k,h⟩)

/-- The input position must be ground, even when an inserted
    variable would admit a successful substitution. -/
def wrong := pack (restore ((fields (sample true).problem).1,
  [(a,b)],TinyRigid.Yv,.fork (TreeTest.literal a) (.fork x x)))

#guard (decode wrong).isNone
#guard RigidBits.verify wrong solution
#guard !verify wrong solution
#guard verify yes solution
#guard !verify no solution
#guard seek yes 1 == some solution
#guard seek no 2 == none
#guard (decode RigidBits.Controls.yes).isNone
#guard (decode yes.dropLast).isNone
#guard (decode (no ++ [true])).isNone

open TinyRigid.Controls (states letters)

abbrev machine := TinyRigid.Controls.first

theorem accepts (w : Bits) : Yes (target machine states letters (true :: w)) := by
  rw [target_iff]
  exact (Turing.Machine.halts_iff _ _).mpr ⟨0,rfl⟩

theorem rejects (w : Bits) : ¬ Yes (target machine states letters (false :: w)) := by
  rw [target_iff]
  intro h
  obtain ⟨n,e⟩ := (Turing.Machine.halts_iff _ _).mp h
  rw [TinyRigid.Controls.repeat_zero] at e
  contradiction

private theorem charge (x y k : Nat) (h : 2 * x = 3 * y) (e : y = k) :
    x = 3 * k / 2 := by omega

theorem cost_false : bitCost machine states letters false = 2979 :=
  charge _ _ 1986 (twice_bitCost machine states letters false) TinyRigid.Controls.cost_false

theorem cost_true : bitCost machine states letters true = 2982 :=
  charge _ _ 1988 (twice_bitCost machine states letters true) TinyRigid.Controls.cost_true

private theorem total (f : Bool → Nat) (e : f false = 2979) (g : f true = 2982)
    (w : Bits) : (w.map f).sum = 2979 * w.length + 3 * w.count true := by
  induction w with
  | nil => simp
  | cons d w ih =>
    cases d <;>
      simp only [List.map_cons,List.sum_cons,List.length_cons,List.count_cons,
        e,g] <;> simp <;> omega

theorem length (w : Bits) :
    (target machine states letters w).length =
      (target machine states letters []).length + 2979 * w.length + 3 * w.count true := by
  rw [input_exact machine states letters w,total _ cost_false cost_true,Nat.add_assoc]

end JCA.RigidBits.Tiny.Controls
