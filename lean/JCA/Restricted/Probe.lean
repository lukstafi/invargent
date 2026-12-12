import JCA.Restricted.Profile
import JCA.Restricted.Tiny
import JCA.Restricted.Controls
import JCA.Restricted.Width

namespace JCA.Restricted.Shallow.Probe
open Programs Binary.Signature Pattern Branching

/-- The first arm needs x = a. The second needs the same or x = f(a,a).
    Both premises are empty. -/
def input (flip : Bool) : Spec Unit Unit where
  xs := Separate.one
  ys := Separate.one
  k _ _ := hole ()
  copy := id
  residual _ _ := rfl
  c i := ⟨hole (),if i && flip then fork leaf leaf else leaf⟩

abbrev P (flip : Bool) := (input flip).program
attribute [local instance] Decision.termEq

local instance (b i : Bool) : DecidableEq ((P b).β i) :=
  inferInstanceAs (DecidableEq (input b).Field)
local instance (b i : Bool) : DecidableEq ((P b).γ i) :=
  inferInstanceAs (DecidableEq (input b).Param)

def measures (flip : Bool) :=
  let p := P flip
  (noCross p,bounded p 3,bounded p 2,independent p,Controls.tag (solve p Spec.syms))

#guard measures false == (true,true,false,false,0)
#guard measures true == (true,true,false,false,0)
#guard (input false).volume == 6
#guard (input true).volume == 8

def candidate (b : Bool) (_ : Unit) : (P b).Term (Option Unit) :=
  (input b).tuple ((input b).expand (fun _ => (input b).old leaf))

#guard check (P false) (candidate false)
#guard !check (P true) (candidate true)

theorem accepted (Γ : InvarGenT.Env) (inv : InvarGenT.Invariant) :
    Core.Inhabits (P false) Spec.syms Γ inv := by
  apply ((input false).reduce Γ inv).mpr
  let q : Unit → (P false).Term Unit := fun _ => (input false).old leaf
  refine ⟨Unit,q,fun i => ⟨?_,?_⟩⟩
  · exact ⟨fun _ => (q ()).eval (fun _ => (P false).R),fun _ => (P false).R,fun _ => rfl⟩
  · rintro b ⟨θ,h⟩
    cases i <;> exact (h ()).trans (congr_eval _ fun _ occ => by
      obtain ⟨j,_⟩ := (input false).code.occurs_of_term ((P false).extend.occurs_of_term occ)
      exact nomatch j)

theorem rejected (Γ : InvarGenT.Env) (inv : InvarGenT.Invariant) :
    ¬ Core.Inhabits (P true) Spec.syms Γ inv := by
  intro h
  obtain ⟨_,q,ok⟩ := ((input true).reduce Γ inv).mp h
  obtain ⟨b,e⟩ := (ok false).1
  have one := (ok false).2 b e
  have two := (ok true).2 b e
  change b () = _ at one two
  cases (Tree.node.inj (one.symm.trans two)).1

theorem raw (flip : Bool) :
    HasPrefixAnswer (P flip).univ (P flip).premise (P flip).conclusion ↔ flip = false := by
  rw [Equivalence.raw Spec.syms (fun _ _ => False) (fun _ => True)]
  cases flip
  · exact iff_of_true (accepted _ _) rfl
  · exact iff_of_false (rejected _ _) (by decide)

end JCA.Restricted.Shallow.Probe
