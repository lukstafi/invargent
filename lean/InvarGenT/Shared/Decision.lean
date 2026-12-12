import InvarGenT.Shared.Check
import InvarGenT.Indexed.Environment
import InvarGenT.Linear.Pipeline

namespace InvarGenT.Runtime.Shared.ContractSpec
open Indexed Linear.Presburger

variable (s : ContractSpec)

def single : F := .ex [0] (.all [1] (s.challenge (.var 0)))
def shared : F := .ex [0] (s.challenge (.var 0))

theorem single_iff (ρ : Val) :
    valid ρ s.single ↔ Typed Service.weak false s.service.globals s.service.client (.int 0) := by
  rw [s.service.original]
  constructor
  · rintro ⟨σ,h⟩
    have key (z : Int) := (s.challenge_iff (update [1] (update [0] ρ σ) (fun _ => z))
      (.var 0)).mp (h (fun _ => z))
    exact ⟨σ 0,(key 0).1,fun z => (key z).2⟩
  · rintro ⟨k,pre,ok⟩
    refine ⟨fun _ => k,fun τ => ?_⟩
    exact (s.challenge_iff (update [1] (update [0] ρ (fun _ => k)) τ) _).mpr ⟨pre,ok (τ 1)⟩

theorem shared_iff :
    (∀ ρ, valid ρ s.shared) ↔ s.service.Safe := by
  rw [s.service.test_iff_hindsight]
  constructor
  · intro yes
    have pick (z : Int) : ∃ k, s.service.pre k ∧ (s.service.post k z → z = 0) := by
      obtain ⟨σ,ok⟩ := yes (fun _ => z)
      exact ⟨σ 0,(s.challenge_iff (update [0] (fun _ => z) σ) (.var 0)).mp ok⟩
    obtain ⟨a,p,_⟩ := pick 0
    exact ⟨⟨a,p⟩,pick⟩
  · rintro ⟨_,choose⟩ ρ
    obtain ⟨k,pre,ok⟩ := choose (ρ 1)
    exact ⟨fun _ => k,(s.challenge_iff (update [0] ρ (fun _ => k)) (.var 0)).mpr ⟨pre,ok⟩⟩

def fragment := supported (s.challenge (.var 0))

theorem original_decision (h : s.fragment) (n : Nat) :
    verify n s.single ↔ Typed Service.weak false s.service.globals s.service.client (.int 0) := by
  rw [verify_iff (p := s.single) h]
  exact ⟨fun yes => (s.single_iff _).mp (yes (fun _ => 0)),fun ok ρ => (s.single_iff ρ).mpr ok⟩

theorem shared_decision (h : s.fragment) (n : Nat) :
    verify n s.shared ↔ s.service.Safe :=
  (verify_iff (p := s.shared) h n).trans s.shared_iff

theorem derive_decision (h : s.fragment) (n : Nat) :
    verify n s.shared ↔ Derives Service.weak s.service.globals s.service.client (.int 0) :=
  (s.shared_decision h n).trans s.service.complete.symm

end InvarGenT.Runtime.Shared.ContractSpec
