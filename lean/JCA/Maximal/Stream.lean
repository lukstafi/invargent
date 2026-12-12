import JCA.Maximal.Stages
import JCA.Maximal.Equations

namespace JCA.Maximal
open Pattern Certificate

variable {S I X : Type} {rank : S → Nat} {n k l : Nat}

def At (k : Nat) (R : Public rank n) :=
  ∃ (H : Type) (P : Tuple rank n H), inst P = R ∧ height P = k

theorem At.unique (A : Alphabet rank) {R : Public rank n}
    (a : At k R) (b : At l R) : k = l := by
  obtain ⟨_,_,e,rfl⟩ := a
  obtain ⟨_,_,f,rfl⟩ := b
  exact height_eq A (e.trans f.symm)

variable (U : Fin n → Prop) [DecidablePred U] [DecidableEq S]
  (rows : List I) (letters : List S) (D C : I → Constraint rank (Fin n))
  (base : Tree rank)

def stage (k : Nat) : List (Candidate rank n) :=
  (frontier (covers base) (bounded U rows letters D C k)).filter fun P => height P == k

variable (A : Alphabet rank) (all : ∀ i, i ∈ rows) (full : ∀ s, s ∈ letters)

include A all full in
theorem stage_sound {P} (mem : P ∈ stage U rows letters D C base k) :
    IsMax U D C (inst P) ∧ height P = k := by
  have front := frontier_spec _ (covers_iff (X := Nat) (Y := Nat) A base)
    (bounded U rows letters D C k)
  obtain ⟨m,h⟩ := List.mem_filter.mp mem
  obtain ⟨ok,short⟩ := bounded_sound U rows letters D C A all full (front.from_pool P m)
  refine ⟨⟨ok,?_⟩,eq_of_beq h⟩
  intro R valid above
  obtain ⟨_,Q,rfl⟩ := valid.pattern A
  obtain ⟨T,mt,same⟩ := bounded_complete U rows letters D C A all full Q valid
    (Nat.le_trans (height_mono A above) short)
  rw [← same] at above ⊢
  exact front.maximal m mt above

include A all full in
theorem stage_complete {R : Public rank n} (ok : IsMax U D C R) (h : At k R) :
    ∃ P ∈ stage U rows letters D C base k, inst P = R := by
  obtain ⟨_,Q,rfl,rfl⟩ := h
  have front := frontier_spec _ (covers_iff (X := Nat) (Y := Nat) A base)
    (bounded U rows letters D C (height Q))
  obtain ⟨T,m,same⟩ := bounded_complete U rows letters D C A all full Q ok.1 (Nat.le_refl _)
  obtain ⟨P,mp,above⟩ := front.dominates T m
  rw [same] at above
  have valid := (bounded_sound U rows letters D C A all full (front.from_pool P mp)).1
  have eq := above.eq (ok.2 _ valid above)
  exact ⟨P,List.mem_filter.mpr ⟨mp,beq_iff_eq.mpr (height_eq A eq)⟩,eq⟩

/-- Finite stage k emits exactly the globally maximal public answers of
    height k. No check of higher stages is needed. -/
def stream (k : Nat) : List (Presentation rank n) :=
  (stage U rows letters D C base k).map fun P => Decision.Finite.emit U P

include A all full in
theorem output_sound {E} (m : E ∈ stream U rows letters D C base k) :
    Valid U E ∧ IsMax U D C (projects E) ∧ At k (projects E) := by
  obtain ⟨P,mem,rfl⟩ := List.mem_map.mp m
  obtain ⟨ok,h⟩ := stage_sound U rows letters D C base A all full mem
  have fresh := ((admissible_iff A P).mp ok.1).1
  rw [Decision.Finite.emit_eq U P fresh,(presentation_exact U P).eq]
  exact ⟨presentation_valid U P fresh,ok,_,P,rfl,h⟩

include A all full in
theorem output_iff (R : Public rank n) :
    (∃ E ∈ stream U rows letters D C base k, projects E = R) ↔
      IsMax U D C R ∧ At k R := by
  constructor
  · rintro ⟨_,m,rfl⟩
    exact (output_sound U rows letters D C base A all full m).2
  · rintro ⟨ok,h⟩
    obtain ⟨P,m,rfl⟩ := stage_complete U rows letters D C base A all full ok h
    have fresh := ((admissible_iff A P).mp ok.1).1
    refine ⟨_,List.mem_map.mpr ⟨P,m,rfl⟩,?_⟩
    rw [Decision.Finite.emit_eq U P fresh]
    exact (presentation_exact U P).eq

include A all full in
theorem all_iff (R : Public rank n) :
    (∃ k, ∃ E ∈ stream U rows letters D C base k, projects E = R) ↔ IsMax U D C R := by
  simp only [output_iff U rows letters D C base A all full]
  constructor
  · exact fun ⟨_,h,_⟩ => h
  · intro h
    obtain ⟨H,P,eq⟩ := h.1.pattern A
    exact ⟨height P,h,H,P,eq.symm,rfl⟩

include A all full in
theorem antichain (k) :
    (stream U rows letters D C base k).Pairwise
      (fun E F => Incomparable (projects E) (projects F)) := by
  have front := frontier_spec _ (covers_iff (X := Nat) (Y := Nat) A base)
    (bounded U rows letters D C k)
  have independent : (stage U rows letters D C base k).Pairwise
      (fun P Q => Incomparable (inst P) (inst Q)) := front.antichain.filter _
  have fresh P mem := ((admissible_iff A P).mp
    (stage_sound U rows letters D C base (k := k) A all full mem).1.1).1
  rw [stream,List.pairwise_map]
  exact independent.imp_of_mem (fun {P Q} mp mq h => by
    rw [Decision.Finite.emit_eq U P (fresh _ mp),Decision.Finite.emit_eq U Q (fresh _ mq),
      (presentation_exact U P).eq,(presentation_exact U Q).eq]
    exact h)

include A all full in
theorem distinct_stages {E F}
    (he : E ∈ stream U rows letters D C base k) (hf : F ∈ stream U rows letters D C base l)
    (same : projects E = projects F) : k = l := by
  have e := (output_sound U rows letters D C base A all full he).2.2
  have f := (output_sound U rows letters D C base A all full hf).2.2
  rw [same] at e
  exact e.unique A f

end JCA.Maximal
