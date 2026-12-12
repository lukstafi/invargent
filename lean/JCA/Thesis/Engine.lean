import JCA.Thesis.FlatGame

namespace JCA.Thesis

variable {S K X : Type} {F : Signature S K} {Y V : S → Type} {L : Language S}

/-- A uniform interface permits the exceptional product case to use the
    same witness and enumeration proofs as the ordinary type algebra. -/
structure Engine (F : Signature S K) (L : Language S) where
  positive : {X : Type} → {Y : S → Type} →
    Scope X Y → Formula F L X Y → Option (Batch L)
  strict : {X : Type} → {Y : S → Type} →
    Scope X Y → Formula F L X Y → Formula F L X Y → Option (Batch L)

structure Engine.Correct (a : Engine F L) (M : Model L V) : Prop where
  positive : ∀ {X : Type} {Y : S → Type} (c : Scope X Y) (D : Formula F L X Y),
    Accepted M (a.positive c D) ↔ c.q.Wins (D.Holds M)
  strict : ∀ {X : Type} {Y : S → Type} (c : Scope X Y) (D C : Formula F L X Y),
    Accepted M (a.strict c D C) ↔ Live (D.Holds M) (C.Holds M)

variable [DecidableEq S]

namespace Engine
variable [DecidableEq K]

def general (F : Signature S K) (L : Language S) : Engine F L where
  positive c A := letI := c.q.types.decEq; c.positive A
  strict c D C := letI := c.q.types.decEq; c.strict D C

theorem general_correct {M : Model L V} (many : Ty.Diverse F V) (init : ∀ s, V s) :
    (general F L).Correct M where
  positive c A := letI := c.q.types.decEq; c.positive_iff M A many init
  strict c D C := letI := c.q.types.decEq; c.strict_iff M D C many

end Engine

namespace Flat

variable (d : Flat F) (c : Scope X Y) (s : S)

def positions : List (d.At s) :=
  (List.ofFn id).filterMap fun j : d.Field =>
    if h : d.sort j = s then some ⟨j,h⟩ else none

theorem positions_cover (j : d.At s) : j ∈ d.positions s := by
  obtain ⟨j,h⟩ := j
  exact List.mem_filterMap.mpr ⟨j,List.mem_ofFn.mpr ⟨j,rfl⟩,dif_pos h⟩

def names : List (d.Names X Y s) :=
  (c.side s).map .inl ++
    c.types.flatMap fun x => (d.positions s).map fun j => .inr (x,j)

theorem names_cover (i : d.Names X Y s) : i ∈ d.names c s := by
  rcases i with y | ⟨x,j⟩
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨y,c.allSide s y,rfl⟩)
  · exact List.mem_append_right _
      (List.mem_flatMap.mpr ⟨x,c.allTypes x,List.mem_map.mpr ⟨j,d.positions_cover s j,rfl⟩⟩)

def namesDec : DecidableEq (d.Names X Y s) := by
  letI := c.q.types.decEq
  letI := (c.q.side s).decEq
  exact inferInstanceAs (DecidableEq (Y s ⊕ (X × d.At s)))

local instance dec : DecidablePred (d.schedule c.q s).input
  | .inl y => c.sideDec s y
  | .inr p => c.typeDec p.1

def closed (A : Pure L (d.Names X Y) s) : Query L s :=
  letI := d.namesDec c s
  let q := d.schedule c.q s
  ⟨d.Names X Y,d.names c s,d.names_cover c s,q.linear (d.names c s),dec d c s,
    fun {_ _} eq => q.distinct (d.names_cover c s) eq,[],A,.inl rfl⟩

def live (D C : Pure L (d.Names X Y) s) : Query L s :=
  letI := d.namesDec c s
  let q := Schedule.universal (d.Names X Y s)
  letI : DecidablePred q.input := fun _ => .isTrue trivial
  ⟨d.Names X Y,d.names c s,d.names_cover c s,q.linear (d.names c s),
    inferInstanceAs (DecidablePred q.input),fun {_ _} eq => q.distinct (d.names_cover c s) eq,
    D,C,.inr (fun _ => trivial)⟩

variable (M : Model L V)

theorem closed_iff (A : Pure L (d.Names X Y) s) (init : V s) :
    (d.closed c s A).Positive M ↔ (d.schedule c.q s).Wins (A.Holds M) := by
  letI := d.namesDec c s
  have topEq : Pure.Holds M ([] : Pure L (d.Names X Y) s) = (fun _ => True) := by
    funext r; simp [Pure.Holds]
  change (∃ R, ((d.schedule c.q s).linear (d.names c s)).Answer
    (Pure.Holds M []) (A.Holds M) R) ↔ _
  rw [topEq,← Schedule.closed _ init,← Schedule.linear_iff _ (d.names_cover c s)]

theorem live_iff (D C : Pure L (d.Names X Y) s) :
    (d.live c s D C).Positive M ↔ Live (D.Holds M) (C.Holds M) := by
  letI := d.namesDec c s
  let q := Schedule.universal (d.Names X Y s)
  letI : DecidablePred q.input := fun _ => .isTrue trivial
  have eq (R : (d.Names X Y s → V s) → Prop) :
      (q.linear (d.names c s)).Answer (D.Holds M) (C.Holds M) R ↔
        q.Answer (D.Holds M) (C.Holds M) R :=
    and_congr (q.linear_iff (d.names_cover c s) R).symm Iff.rfl
  exact (exists_congr eq).trans (Schedule.strict _ _).symm

def engine (L : Language S) : Engine F L where
  positive c D := some (fun s => d.closed c s (d.purePart D s))
  strict c D C := some (fun s => d.live c s (d.purePart D s) (d.purePart C s))

theorem engine_correct (init : ∀ s, V s) : (d.engine L).Correct M where
  positive c D := (forall_congr' (fun s =>
    d.closed_iff c s M (d.purePart D s) (init s))).trans (d.game c.q M D init).symm
  strict c D C := (forall_congr' (fun s =>
    d.live_iff c s M (d.purePart D s) (d.purePart C s))).trans (d.branch M D C).symm

end Flat
end JCA.Thesis
