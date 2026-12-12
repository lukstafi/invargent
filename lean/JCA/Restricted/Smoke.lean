import JCA.Restricted.Solve
import JCA.Restricted.Controls
import JCA.Restricted.Diagonal
import JCA.Restricted.Tiny
import JCA.Restricted.Raw
import JCA.Restricted.Reduction
import JCA.Programs.Select

namespace JCA.Restricted.Smoke
open Programs Pattern

local instance (b i : Bool) : DecidableEq ((Diagonal.sample b).β i) :=
  inferInstanceAs (DecidableEq Bool)
local instance (b i : Bool) : DecidableEq ((Diagonal.sample b).γ i) :=
  inferInstanceAs (DecidableEq Unit)

#guard Controls.tag (solve (Diagonal.sample false) Diagonal.symbols) == 2
#guard Controls.tag (solve (Diagonal.sample true) Diagonal.symbols) == 1

local instance (b i : Bool) : DecidableEq ((Controls.hidden b).β i) :=
  inferInstanceAs (DecidableEq Bool)
local instance (b i : Bool) : DecidableEq ((Controls.hidden b).γ i) :=
  inferInstanceAs (DecidableEq Unit)

#guard Controls.tag (solve (Controls.hidden true) Controls.letters) == 0

/-- One field β. Both consumers need β = f(γ,A). The written
    domain fixes β = f(f(x,x),A), so the call must construct f(x,x). -/
def nested : Program Diagonal.rank Unit where
  xs := Controls.unit
  β _ := Unit
  γ _ := Unit
  beta _ := Controls.unit
  gamma _ := Controls.unit
  K _ _ := hole ()
  U _ _ := Diagonal.pair (hole ()) (Diagonal.lit false)

local instance (i) : DecidableEq (nested.β i) := inferInstanceAs (DecidableEq Unit)
local instance (i) : DecidableEq (nested.γ i) := inferInstanceAs (DecidableEq Unit)

def Q (_ : Unit) : nested.Term Unit :=
  nested.extend.term (Diagonal.pair (Diagonal.pair (hole ()) (hole ())) (Diagonal.lit false))

attribute [local instance] Decision.termEq

def builds (i : Bool) :=
  decide (synthesize nested Q i () =
    nested.extend.term (Diagonal.pair (hole (.inl ())) (hole (.inl ()))))

#guard check nested Q
#guard builds false
#guard builds true

theorem written : nested.Solution (Plan.install nested Q nested.result (synthesize nested Q)) := by
  have ok := (check_iff nested Q).mp (by decide)
  exact Plan.accepted _ _ _ _ ok (calls _ _ ok) (by simp)

open Chains (Data)
open Chains.Controls (conflict)

def tiny (w : Data Bool) := Shallow.compile (Fixed.Pin.pin (conflict true) () w)

theorem shallow (w : Data Bool) (Γ : InvarGenT.Env) (inv : InvarGenT.Invariant) :
    NoCross (tiny w) ∧ Bounded (tiny w) 3 ∧
      (Core.Inhabits (tiny w) Shallow.Spec.syms Γ inv ↔ w = .leaf true) ∧
      (HasPrefixAnswer (tiny w).univ (tiny w).premise (tiny w).conclusion ↔ w = .leaf true) := by
  obtain ⟨none,_,bound,h,k⟩ := Shallow.reduction (Fixed.Pin.pin (conflict true) () w) Γ inv
  have eq := (exists_congr (Fixed.Pin.solves (conflict true) () w)).trans (Fixed.Pin.choice w)
  exact ⟨none,bound,h.trans eq,k.trans eq⟩

theorem variants (w : Data Bool) (Γ : InvarGenT.Env) (inv : InvarGenT.Invariant) :
    (Core.Inhabits (Tagged.instanceOf (conflict true) () w) Tagged.alphabet Γ inv ↔
      w = .leaf true) ∧
    (Core.Inhabits (Wide.instanceOf (conflict true) () w) Grid.alphabet Γ inv ↔
      w = .leaf true) ∧
    (Core.Inhabits (Separate.instanceOf (conflict true) () w) Tagged.alphabet Γ inv ↔
      w = .leaf true) ∧
    (Packed.Inhabits (Fixed.Pin.matchOf (conflict true) () w) Γ inv ↔ w = .leaf true) :=
  ⟨(Tagged.instance_iff _ _ _ _ _).trans (Fixed.Pin.choice _),
   (Wide.instance_iff _ _ _ _ _).trans (Fixed.Pin.choice _),
   (Separate.pinned _ _ _ _ _).2.2.trans (Fixed.Pin.choice _),
   (Packed.pinned _ _ _ _ _).trans (Fixed.Pin.choice _)⟩

end JCA.Restricted.Smoke
