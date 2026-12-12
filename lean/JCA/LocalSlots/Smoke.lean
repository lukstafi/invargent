import JCA.LocalSlots.Cost
import JCA.LocalSlots.Single
import JCA.LocalSlots.Rates
import JCA.LocalSlots.Remember
import JCA.LocalSlots.Uniform
import JCA.Restricted.Probe

namespace JCA.LocalSlots.Smoke
open Programs Pattern

/-- Two targets f(a), f(b), m copies of a single donor profile. -/
def examplePins := Colours.pins (Nat.succ_pos 1) 1 0

abbrev PinsP (m : Nat) := examplePins.program m

def sample := examplePins.examplePacket
def merged := packet (PinsP 2) (fun _ => hole 0)
def small := Compile.table
  [examplePins.donor,examplePins.goal 0,examplePins.goal 1] [hole 0,hole 1]

#guard Packet.check sample
#guard !Packet.check merged
#guard Machine.run [sample] (PinsP 2)
#guard Machine.run [sample] (PinsP 5)
#guard !Machine.run [sample] (PinsP 1)
#guard (replay (PinsP 4) [merged,sample]).isSome
#guard !(replay (PinsP 4) [merged]).isSome
#guard Machine.run small (PinsP 3)
#guard !Machine.run small (PinsP 1)

def verified (m : Nat) :=
  match solve (PinsP m) small with
  | some q => Restricted.check (PinsP m) q
  | none => false

#guard verified 2
#guard verified 3
#guard !verified 1

theorem exact (m : Nat) :
    HasPrefixAnswer (PinsP m).univ (PinsP m).premise (PinsP m).conclusion ↔ 2 ≤ m :=
  examplePins.raw m (Colours.distinct (Nat.succ_pos 1) 1 0) (Colours.alphabet 2)

theorem all_queries (m : Nat) : Machine.run [sample] (PinsP m) = true ↔
    HasPrefixAnswer (PinsP m).univ (PinsP m).premise (PinsP m).conclusion :=
  (examplePins.exact_example m (Nat.succ_pos 1)
    (Colours.distinct (Nat.succ_pos 1) 1 0) (Colours.alphabet 2)).trans (exact m).symm

/-- A complete training instance on one profile. -/
def training (k : Nat) :=
  Learn.stage (Colours.alphabet 2) [examplePins.donor] k

abbrev donors (m : Nat) := (examplePins.select []).program m

#guard (training 0).length == 0
#guard (training 1).length == 1
#guard (training 2).length == 2
#guard (training 3).length == 2
#guard !Machine.run (training 1) (donors 1)
#guard Machine.run (training 2) (donors 5)

theorem trained : Learn.Ready [examplePins.donor] (training 2) :=
  Learn.one _ _ ((Packet.check_iff _).mp (by decide))

theorem converged (k : Nat) (h : 2 ≤ k) : training k = training 2 :=
  Learn.stable _ _ trained h

namespace Example

def learned := (Cache.empty 4 2 2).remember (PinsP 2) (Colours.alphabet 2)
  (examplePins.scheme 2 (Nat.le_refl _))

def untrusted := (Cache.empty 4 2 2).remember (PinsP 2) (Colours.alphabet 2) (fun _ => hole 0)

def outcome {k p d : Nat} (c : Cache k p d) (m : Nat) :=
  match query c (PinsP m) (Colours.alphabet 2) with
  | .outside => 0
  | .miss => 1
  | .found q => if Restricted.check (PinsP m) q then 2 else 3

#guard outcome learned 1 == 1
#guard outcome learned 2 == 2
#guard outcome learned 5 == 2
#guard outcome untrusted 2 == 1
#guard outcome (Cache.empty 2 2 2) 2 == 0
#guard outcome (Cache.empty 4 0 2) 2 == 0
#guard outcome (Cache.empty 4 2 1) 2 == 0

end Example

namespace Universal

def key : Ranked.Key (Colours.rank 2 1) 4 2 :=
  Ranked.number (Colours.alphabet 2) (by decide) (by rintro (_|_) <;> simp [Colours.rank])

def canonical := packet (key.rename (PinsP 2))
  (fun x => (key.up (PinsP 2)).term
    (numbered (PinsP 2).xs (examplePins.scheme 2 (Nat.le_refl _)) x))

def solve (m : Nat) :=
  match key.solve (PinsP m) [canonical] with
  | some q => Restricted.check (PinsP m) q
  | none => false

#guard Packet.check canonical
#guard key.run (PinsP 3) [canonical]
#guard solve 3
#guard !solve 1
#guard Decision.height (key.restore (PinsP 3) (3,2)) == 3

end Universal

namespace Hidden

def dead (test : Bool) : Program (Colours.rank 2 1) (Fin 0) where
  xs := Pins.indices 0
  β _ := Unit
  γ _ := Unit
  beta _ := ⟨[()],by simp,by simp⟩
  gamma _ := ⟨[()],by simp,by simp⟩
  K _ := Fin.elim0
  U _ _ := if test then lift examplePins.atom else hole ()

local instance (t i : Bool) : DecidableEq ((dead t).β i) := inferInstanceAs (DecidableEq Unit)
local instance (t i : Bool) : DecidableEq ((dead t).γ i) := inferInstanceAs (DecidableEq Unit)

#guard Machine.run [[]] (dead false)
#guard !Machine.run [[]] (dead true)
#guard !(clear (dead true))

end Hidden

namespace Nonlinear
open Restricted.Shallow.Probe

attribute [local instance] Decision.termEq
local instance (b i : Bool) : DecidableEq ((P b).β i) :=
  inferInstanceAs (DecidableEq (input b).Field)
local instance (b i : Bool) : DecidableEq ((P b).γ i) :=
  inferInstanceAs (DecidableEq (input b).Param)

def packed (b : Bool) := packet (P b) (numbered (P b).xs (candidate b))

#guard Packet.check (packed false)
#guard !Packet.check (packed true)
#guard Machine.run [packed false] (P false)
#guard (replay (P false) [packed false]).isSome
#guard !(replay (P true) [packed true]).isSome

end Nonlinear
end JCA.LocalSlots.Smoke
