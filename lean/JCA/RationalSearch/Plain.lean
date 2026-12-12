import JCA.RationalSearch.Visit
import JCA.RationalWire.Pack

namespace JCA.RationalSearch
variable {S X Q : Type} {rank : S → Nat}

theorem replay_iff (qs : List Q) (l r : Q → RationalReplay.Pin rank X)
    (C D : Constraint rank (Q ⊕ X)) :
    Answer (fun b => RationalReplay.premise qs (if b then r else l))
      (fun b => if b then D else C) ↔ RationalReplay.Answer qs l r C D := by
  simp [Answer,Accepts,RationalReplay.Answer,Bool.forall_bool]

theorem accepts_one (L : RationalWire.Alphabet rank) {H : Type}
    (D C : Bool → Constraint rank X) (E : Constraint rank (X ⊕ H)) :
    Accepts D C [L.pack E] ↔ Accepts D C E := by
  simp [Accepts,RationalReplay.Satisfies,Rational.projects,L.holds]

variable [DecidableEq S] [DecidableEq X] (ss : Cover S) (xs : Cover X)

def plainStage (P : RationalWire.Plain rank X) (n : Nat) :=
  stage ss xs (fun b => [P.D b]) (fun b => [P.C b]) n

theorem plain_iff (A : Alphabet S) (P : RationalWire.Plain rank X) :
    (∃ n, (plainStage ss xs P n).isSome = true) ↔ P.Yes :=
  search_iff ss xs (fun b => [P.D b]) (fun b => [P.C b]) A

def alphabet (L : RationalWire.Alphabet rank) : Alphabet S :=
  ⟨L.a,L.f,by intro eq; have h := L.nullary; rw [eq,L.binary] at h; contradiction⟩

/-- In the packed format each branch has one premise and one
    conclusion equation. Return a single answer equation too. The
    search stops generating candidates on its first success. -/
def packedStage (L : RationalWire.Alphabet rank) (P : RationalWire.Plain rank X) (n : Nat) :=
  (tryStage ss xs (alphabet L) (fun b => [P.D b]) (fun b => [P.C b]) n).map L.pack

theorem packedStage_eq (L : RationalWire.Alphabet rank) (P : RationalWire.Plain rank X) (n : Nat) :
    packedStage ss xs L P n = (plainStage ss xs P n).map L.pack := by
  rw [packedStage,tryStage_eq]
  rfl

theorem packed_sound (L : RationalWire.Alphabet rank) (P : RationalWire.Plain rank X)
    {n : Nat} {e : Eqn rank (X ⊕ (Fin n ⊕ Fin n))}
    (hit : packedStage ss xs L P n = some e) :
    ∀ b, RationalReplay.Satisfies [P.D b] [P.C b] (Rational.projects [e]) := by
  rw [packedStage_eq] at hit
  obtain ⟨E,h,rfl⟩ := Option.map_eq_some'.mp hit
  exact (accepts_one L _ _ _).mpr (stage_sound ss xs _ _ (alphabet L) h)

theorem packed_iff (L : RationalWire.Alphabet rank) (P : RationalWire.Plain rank X) :
    (∃ n, (packedStage ss xs L P n).isSome = true) ↔ P.Yes := by
  simpa [packedStage_eq] using plain_iff ss xs (alphabet L) P

end JCA.RationalSearch
