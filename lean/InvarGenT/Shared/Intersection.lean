import InvarGenT.Shared.Packet

namespace InvarGenT.Runtime.Shared.Service

variable (s : Service)

def onlyZero (ks : Int → Prop) :=
  ∀ z, (∀ k, ks k → s.post k z) → z = 0

def criterion := (∃ k, s.pre k) ∧ s.onlyZero s.pre

theorem hindsight :
    s.criterion ↔ (∃ k, s.pre k) ∧ ∀ z, ∃ k, s.pre k ∧ (s.post k z → z = 0) := by
  constructor
  · rintro ⟨⟨k,h⟩,all⟩
    refine ⟨⟨k,h⟩,fun z => ?_⟩
    by_cases good : z = 0
    · exact ⟨k,h,fun _ => good⟩
    · have bad : ¬∀ a, s.pre a → s.post a z := fun e => good (all z e)
      obtain ⟨a,no⟩ := Classical.not_forall.mp bad
      exact ⟨a,Classical.byContradiction (fun hn => no (fun p => (hn p).elim)),
        fun q => (no (fun _ => q)).elim⟩
  · rintro ⟨sat,test⟩
    refine ⟨sat,fun z post => ?_⟩
    obtain ⟨k,pre,ok⟩ := test z
    exact ok (post _ pre)

def views (inv : Invariant) {I : Type} (first : I) (key : I → Int)
    (ok : ∀ i, s.pre (key i)) : Views inv s.globals s.pat request where
  I := I
  first := first
  type i := packet (key i)
  derivation i := s.use_iff.mpr ⟨key i,ok i,rfl⟩
  fits i := s.fits (key i)
  numeric i Δ bind := by
    obtain ⟨z,_,rfl⟩ := (s.binds (key i) Δ).mp bind
    intro e he
    obtain rfl := List.mem_singleton.mp he
    exact ⟨z,rfl⟩

theorem derive (inv : Invariant) {I : Type} (first : I) (key : I → Int)
    (ok : ∀ i, s.pre (key i))
    (force : ∀ z, (∀ i, s.post (key i) z) → z = 0) :
    Derives inv s.globals s.client (.int 0) := by
  refine .openAll (s.views inv first key ok) ?_
  intro Δ joint
  obtain ⟨z,_,rfl⟩ := (s.binds (key first) Δ).mp (joint first)
  refine .base (c := false) (test_iff.mpr (force z ?_))
  intro i
  obtain ⟨w,post,eq⟩ := (s.binds (key i) _).mp (joint i)
  obtain rfl : z = w := by simpa using eq
  exact post

theorem sufficient (inv : Invariant) (yes : s.criterion) :
    Derives inv s.globals s.client (.int 0) := by
  obtain ⟨⟨k,pre⟩,force⟩ := yes
  refine s.derive inv (I := Subtype s.pre) ⟨k,pre⟩ Subtype.val Subtype.property ?_
  exact fun z all => force z fun j hj => all ⟨j,hj⟩

end InvarGenT.Runtime.Shared.Service
