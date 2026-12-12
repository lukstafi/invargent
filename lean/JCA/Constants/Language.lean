import JCA.Constants.Input

namespace JCA.Constants.Verifier
open DAG

variable {q : Nat} {rank : Fin q → Nat}

def Language (rank : Fin q → Nat) (source : Bits) :=
  ∃ I : Query rank, source = (query rank).pack I ∧
    ∃ D C, I.F.Represents D C ∧ HasPrefixAnswer (universal I.u) D C

def machine (rank : Fin q → Nat) (source witness : Bits) : Bool :=
  match (query rank).exactly source with
  | none => false
  | some I => fits (bits q I.n) witness && bitCheck I.u I.F witness

theorem machine_pack (only : ∀ s, rank s = 0) (I : Query rank) (w : Bits) :
    machine rank ((query rank).pack I) w ↔ bitCheck I.u I.F w := by
  rw [machine,((query rank).exactly_iff _ I).mpr rfl]
  simp only [Bool.and_eq_true,fits_iff]
  exact ⟨And.right,fun ok => ⟨bitCheck_size only ok,ok⟩⟩

theorem machine_iff (only : ∀ s, rank s = 0) (s w : Bits) :
    machine rank s w ↔ ∃ I : Query rank,
      s = (query rank).pack I ∧ bitCheck I.u I.F w := by
  constructor
  · unfold machine
    split
    · simp
    · rename_i I e
      exact fun ok => ⟨I,((query rank).exactly_iff ..).mp e,((Bool.and_eq_true ..).mp ok).2⟩
  · rintro ⟨I,rfl,ok⟩
    exact (machine_pack only I w).mpr ok

theorem bits_mono {q n q' n' : Nat} (hq : q ≤ q') (hn : n ≤ n') :
    bits q n ≤ bits q' n' :=
  Nat.add_le_add hn (maxBits_mono hq hn hn (Nat.le_refl _))

theorem machine_size (only : ∀ s, rank s = 0) {s w : Bits} (ok : machine rank s w) :
    w.length ≤ bits q s.length := by
  obtain ⟨I,rfl,pass⟩ := (machine_iff only _ _).mp ok
  have width := (query_bounds only I).1
  unfold Query.width at width
  exact Nat.le_trans (bitCheck_size only pass) (bits_mono (Nat.le_refl _) (by omega))

theorem language_iff (only : ∀ s, rank s = 0) (A : Alphabet rank) (s : Bits) :
    Language rank s ↔ ∃ w : Bits, w.length ≤ bits q s.length ∧ machine rank s w := by
  constructor
  · rintro ⟨I,rfl,D,C,rep,yes⟩
    obtain ⟨w,_,pass⟩ := (bit_certificate only A I.u rep).mp yes
    have ok := (machine_pack only I w).mpr pass
    exact ⟨w,machine_size only ok,ok⟩
  · rintro ⟨w,_,ok⟩
    obtain ⟨I,eq,pass⟩ := (machine_iff only _ _).mp ok
    have width := bitCheck_size only pass
    have good := pass
    unfold bitCheck at good
    split at good
    · have chk := ((Bool.and_eq_true ..).mp ((Bool.and_eq_true ..).mp good).2).1
      obtain ⟨_,_,_,⟨a,den,_⟩,_⟩ := (check_raw A _ _ _).mp chk
      let rows := fun M : Matrix I.m I.t => fun i => readEdges a (M.get i)
      have rep : I.F.Represents (rows I.F.assumptions) (rows I.F.goals) :=
        ⟨a,den,fun _ => rfl,fun _ => rfl⟩
      exact ⟨I,eq,_,_,rep,(bit_certificate only A I.u rep).mpr ⟨w,width,pass⟩⟩
    · contradiction

theorem language_pack (only : ∀ s, rank s = 0) (A : Alphabet rank) (I : Query rank)
    {D C : Fin I.t → Constraint rank (Fin I.n)} (rep : I.F.Represents D C) :
    Language rank ((query rank).pack I) ↔ HasPrefixAnswer (universal I.u) D C := by
  rw [language_iff only A,bit_certificate only A I.u rep]
  constructor
  · rintro ⟨w,_,ok⟩
    have pass := (machine_pack only I w).mp ok
    exact ⟨_,bitCheck_size only pass,pass⟩
  · rintro ⟨w,_,pass⟩
    have ok := (machine_pack only I w).mpr pass
    exact ⟨_,machine_size only ok,ok⟩

end JCA.Constants.Verifier
