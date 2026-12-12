import InvarGenT.Shared.Exact

namespace InvarGenT.Runtime.Shared.Service

variable (s : Service)

/-- Certificates with a fixed list of service instances. -/
def Certificate (ks : List Int) :=
  ks ≠ [] ∧ (∀ k ∈ ks, s.pre k) ∧ s.onlyZero (· ∈ ks)

theorem certified {ks} (ok : s.Certificate ks) :
    Derives weak s.globals s.client (.int 0) := by
  obtain ⟨nonempty,pre,all⟩ := ok
  cases ks with
  | nil => contradiction
  | cons k ks =>
    apply s.derive weak (I := {a : Int // a ∈ k::ks}) ⟨k,.head _⟩ Subtype.val
    · exact fun p => pre _ p.property
    · exact fun z valid => all z (fun i hi => valid ⟨i,hi⟩)

theorem singleton (inv c) :
    Typed inv c s.globals s.client (.int 0) ↔ ∃ k, s.Certificate [k] := by
  rw [original]
  simp [Certificate,onlyZero]

def Interval (P : Int → Prop) :=
  ∀ a b x, P a → P b → a ≤ x → x ≤ b → P x

/-- At least one possible return matters. With no such return, the
    preconditions on an integer may escape every finite upper bound. -/
def Possible := ∃ z, ∀ k, s.pre k → s.post k z

def Intervals := ∀ k, s.pre k → Interval (s.post k)

theorem excludes (ok : s.Safe) {z} (bad : z ≠ 0) : ∃ k, s.pre k ∧ ¬s.post k z := by
  obtain ⟨k,pre,fail⟩ := (s.test_iff_hindsight.mp ok).2 z
  exact ⟨k,pre,fun post => bad (fail post)⟩

/-- One observation excludes −1 and the other excludes 1. Convexity
    and a common possible return exclude everything farther from zero. -/
theorem two (possible : s.Possible) (convex : s.Intervals) :
    s.Safe ↔ ∃ l r, s.Certificate [l,r] := by
  constructor
  · intro safe
    obtain ⟨z,common⟩ := possible
    obtain rfl := (s.necessary safe).2 z common
    obtain ⟨l,hl,lo⟩ := s.excludes safe (z := -1) (by decide)
    obtain ⟨r,hr,hi⟩ := s.excludes safe (z := 1) (by decide)
    refine ⟨l,r,by simp,by simp [hl,hr],?_⟩
    intro x good
    by_cases neg : x < 0
    · exact (lo (convex _ hl x 0 _ (good l (by simp)) (common _ hl) (by omega) (by decide))).elim
    by_cases pos : 0 < x
    · exact (hi (convex _ hr 0 x _ (common _ hr) (good r (by simp)) (by decide) (by omega))).elim
    omega
  · rintro ⟨l,r,checked⟩
    exact s.sound (s.certified checked)

end InvarGenT.Runtime.Shared.Service
