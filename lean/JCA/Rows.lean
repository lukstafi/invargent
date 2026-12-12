import JCA.BinaryTrees

/- The two implications of the binary construction as predicates on ground
   tuples. One Bool selects a group. The proof coordinates are Y (true)
   and Z (false). A template use has one identifier for its two slots. -/
namespace JCA.Binary.Problem
open BinaryJCA.OneConstant JCA.BinaryMarker

variable {G I H X : Type} {L : Layout (G ⊕ I)} (R : Problem L H)

abbrev Coord (H I : Type) := H ⊕ (I × Bool)

def Protects (j : I) : Coord H I → Prop
  | .inl _ => True
  | .inr (i,_) => ¬ R.Available i j

abbrev Edge := (i : I) × R.Use i

structure Plan where
  listing : I → List (Coord H I)
  exactList : ∀ j c, c ∈ listing j ↔ R.Protects j c
  identifier : R.Edge → Raw
  injective : ∀ {u v}, identifier u = identifier v → u = v
  single : ∀ u, One (identifier u)

structure Tuple (X : Type) where
  coord : Coord H I → Bin X
  slot : R.Slot → Bin X

variable {R}

def Slot.edgeId (s : R.Slot) : R.Edge := ⟨s.owner,s.edge⟩

namespace Tuple

def Single (P : R.Tuple X) := (∀ c, One (P.coord c)) ∧ ∀ s, One (P.slot s)

def subst (P : R.Tuple X) (θ : X → Raw) : R.Tuple Empty where
  coord c := (P.coord c).sub θ
  slot s := (P.slot s).sub θ

def inputs (P : R.Tuple X) (x : H) := P.coord (.inl x)
def proofAt (P : R.Tuple X) (i : I) (which : Bool) := P.coord (.inr (i,which))

end Tuple

variable (D : R.Plan)

def Plan.payload (A : R.Tuple Empty) (j : I) :=
  pack ((D.listing j).map A.coord)

def Plan.value (row : Bool) (A : R.Tuple Empty) (s : R.Slot) : Raw :=
  if R.group s.owner = row then .a
  else s.other A.inputs (D.identifier s.edgeId) (D.payload A s.owner)

def Plan.premise (row : Bool) (A : R.Tuple Empty) :=
  ∀ s, A.slot s = D.value row A s

def conclusion (row : Bool) (A : R.Tuple Empty) :=
  ∀ i, A.proofAt i true =
    if R.group i = row then cell L i (encode L A.inputs (R.lhs i)) (A.proofAt i false)
    else A.proofAt i false

/-- Tuple-pattern semantics of the two JCA implications. Consistency
    may use different ground substitutions for the two rows. -/
structure Answer (P : R.Tuple X) : Prop where
  single : P.Single
  witness : ∀ row, ∃ θ : X → Raw, (∀ x, One (θ x)) ∧ D.premise row (P.subst θ)
  relevant : ∀ row (θ : X → Raw), (∀ x, One (θ x)) →
    D.premise row (P.subst θ) → conclusion row (P.subst θ)

theorem Slot.other_ne (s : R.Slot) (d : H → Raw) (tag payload : Raw) :
    s.other d tag payload ≠ .a := by
  unfold other
  split <;> intro h <;> cases h

theorem Slot.other_inj {s t : R.Slot} {d : H → Raw} {x y : Raw}
    (same : s.other d (D.identifier s.edgeId) x = t.other d (D.identifier t.edgeId) y) : s = t := by
  obtain ⟨i,e,p⟩ := s
  obtain ⟨j,f,q⟩ := t
  cases p <;> cases q <;> simp only [other, if_true, Bool.false_eq_true, if_false] at same
  · have h := D.injective (marker_inj same).1
    cases h; rfl
  · exact (marker_ne_patched _ _ _ _ _ same).elim
  · exact (marker_ne_patched _ _ _ _ _ same.symm).elim
  · have h := D.injective (marker_inj (patched_inj same)).1
    cases h; rfl

theorem Slot.one_other (s : R.Slot) {d : H → Raw} {tag payload : Raw}
    (data : ∀ x, One (d x)) (idOk : One tag) (payloadOk : One payload) :
    One (s.other d tag payload) := by
  unfold other
  have tail : One (s.edge.tail d) := by
    cases s.edge with
    | hyp => simp [Use.tail]
    | last => simp [Use.tail, one_encode data]
  split <;> simp [idOk, payloadOk, tail]

theorem protected_smaller {A : R.Tuple Empty} {s : R.Slot} {c : Coord H I}
    (protectedCoord : R.Protects s.owner c) :
    nodes (A.coord c) <
      nodes (s.other A.inputs (D.identifier s.edgeId) (D.payload A s.owner)) := by
  have small : nodes (A.coord c) < nodes (D.payload A s.owner) := by
    apply size_pack
    exact List.mem_map.mpr ⟨c, (D.exactList ..).mpr protectedCoord, rfl⟩
  unfold Slot.other
  split <;> simp only [patched, mark, nodes] <;> omega

end JCA.Binary.Problem

namespace JCA.Binary.Problem

variable {G I H X : Type} {L : Layout (G ⊕ I)} {R : Problem L H}
    {D : R.Plan} {P : R.Tuple X}

/-- A slot has an atom in one witness and a compound term in the other.
    Its root in a tuple pattern must therefore be a parameter. -/
theorem Answer.parameter (ok : Answer D P) (s : R.Slot) :
    ∃ x, P.slot s = .hole x := by
  obtain ⟨left, _, hl⟩ := ok.witness (R.group s.owner)
  obtain ⟨right, _, hr⟩ := ok.witness (!R.group s.owner)
  have atom := hl s
  have compound := hr s
  simp only [Plan.value, if_true, Tuple.subst] at atom
  simp only [Plan.value, Bool.not_eq_self, Bool.eq_not_self, if_false, Tuple.subst] at compound
  cases eq : P.slot s with
  | hole x => exact ⟨x,rfl⟩
  | a =>
    rw [eq] at compound
    exact (Slot.other_ne _ _ _ _ compound.symm).elim
  | b | fork => rw [eq] at atom; contradiction

structure Scoped (P : R.Tuple X) where
  param : R.Slot → X
  hole : ∀ s, P.slot s = .hole (param s)
  unique : ∀ {s t}, param s = param t → s = t
  excluded : ∀ s c, R.Protects s.owner c → ¬ Occurs (param s) (P.coord c)

noncomputable def Answer.scoped (ok : Answer D P) : Scoped P where
  param s := (ok.parameter s).choose
  hole s := (ok.parameter s).choose_spec
  unique := by
    intro s t same
    obtain ⟨θ,_,row⟩ := ok.witness (!R.group s.owner)
    have lhs := row s
    have rhs := row t
    change (P.slot s).sub θ = _ at lhs
    change (P.slot t).sub θ = _ at rhs
    rw [(ok.parameter s).choose_spec, BinaryJCA.Tree.sub, same] at lhs
    rw [(ok.parameter t).choose_spec, BinaryJCA.Tree.sub] at rhs
    have eq := lhs.symm.trans rhs
    unfold Plan.value at eq
    simp only [Bool.eq_not_self, if_false] at eq
    split at eq
    · exact (Slot.other_ne _ _ _ _ eq).elim
    · exact Slot.other_inj D eq
  excluded := by
    intro s c prot occ
    obtain ⟨θ,_,row⟩ := ok.witness (!R.group s.owner)
    have value := row s
    unfold Plan.value at value
    simp only [Bool.eq_not_self, if_false] at value
    have less := protected_smaller D (A := P.subst θ) prot
    rw [← value] at less
    change nodes ((P.coord c).sub θ) < nodes ((P.slot s).sub θ) at less
    rw [(ok.parameter s).choose_spec, BinaryJCA.Tree.sub] at less
    exact Nat.not_le_of_gt less (size_sub occ θ)

end JCA.Binary.Problem
