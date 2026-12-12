import JCA.RigidBits.Enumerate

namespace JCA.RigidBits
open DAG

def seek (s : Bits) (k : Nat) : Option Bits :=
  (decode s).bind fun I => (attempt I k).map cert.pack

theorem seek_sound {s t : Bits} {k : Nat} (hit : seek s k = some t) :
    verify s t = true := by
  obtain ⟨I,h,m⟩ := Option.bind_eq_some.mp hit
  obtain ⟨w,a,rfl⟩ := Option.map_eq_some'.mp m
  exact (verify_iff ..).mpr ⟨I,w,h,rfl,(attempt_sound a).2.2⟩

theorem seek_exact (s : Bits) (k : Nat) :
    (seek s k).isSome = true ↔ ∃ I w, decode s = some I ∧
      height w.1 ≤ k ∧ height w.2 ≤ k ∧ I.Solves (subst w) := by
  constructor
  · intro hit
    obtain ⟨t,h⟩ := Option.isSome_iff_exists.mp hit
    obtain ⟨I,m,e⟩ := Option.bind_eq_some.mp h
    obtain ⟨w,ok,_⟩ := Option.map_eq_some'.mp e
    exact ⟨I,w,m,attempt_sound ok⟩
  · rintro ⟨I,w,m,l,r,h⟩
    simp [seek,m,attempt_complete l r h]

theorem search_iff (s : Bits) : (∃ k, (seek s k).isSome = true) ↔ Yes s := by
  constructor
  · rintro ⟨k,h⟩
    obtain ⟨t,m⟩ := Option.isSome_iff_exists.mp h
    exact (witnessed _).mp ⟨t,seek_sound m⟩
  · rintro ⟨I,m,yes⟩
    obtain ⟨w,ok⟩ := (exists_valid I).mpr yes
    exact ⟨max (height w.1) (height w.2),(seek_exact ..).mpr
      ⟨I,w,m,Nat.le_max_left ..,Nat.le_max_right ..,(validates ..).mp ok⟩⟩

theorem accepts_from (s : Bits) : Yes s ↔
    ∃ n, ∀ k, n ≤ k → (seek s k).isSome = true := by
  rw [← search_iff]
  constructor
  · rintro ⟨n,h⟩
    obtain ⟨I,w,m,l,r,ok⟩ := (seek_exact ..).mp h
    exact ⟨n,fun k le => (seek_exact ..).mpr ⟨I,w,m,Nat.le_trans l le,Nat.le_trans r le,ok⟩⟩
  · rintro ⟨n,h⟩
    exact ⟨n,h n (Nat.le_refl _)⟩

theorem self_search (p : Turing.Diagonal.Program) :
    (∃ k, (seek (reduce p) k).isSome = true) ↔ p.Self :=
  (search_iff _).trans (reduction p)

end JCA.RigidBits
