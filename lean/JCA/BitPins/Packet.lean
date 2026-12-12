import JCA.BitPins.Edges

namespace JCA.BitPins.Emit
open Pattern LinearExamples
open Partition (Instance names names_size names_nd)

abbrev Row := List (Option Bool)

/-- A blank is implicit at the current coordinate. The other two
    possible cells name fixed pins of the target signature. -/
structure Packet where
  width : Nat
  premise : List Edge
  conclusion : List Edge
  rows : List Row
deriving Repr, DecidableEq

variable {S : Type} {rank : S → Nat} (M : Markers rank) {n : Nat}

def variableAt (n i : Nat) : Pattern rank (Fin n) :=
  if h : i < n then hole ⟨i,h⟩ else lift M.base

def equation (n : Nat) (e : Edge) : Eqn rank (Fin n) :=
  ⟨variableAt M n e.1,variableAt M n e.2⟩

def read (n : Nat) (r : Row) (x : Fin n) : Pattern rank (Fin n) :=
  match r[x.val]? with
  | some (some b) => lift (M.pin b)
  | _ => hole x

def Yes (p : Packet) :=
  Plain (p.premise.map (equation M p.width)) (p.conclusion.map (equation M p.width))
    (p.rows.map (read M p.width))

def row (w a i : Nat) : Row :=
  (List.range w).map fun j => if j < a then some ((j+1).testBit i) else none

def rows (w a : Nat) : List Row :=
  ((List.range w).map fun _ => some false) :: (List.range (depth a)).map (row w a)

def assemble (a b : Nat) (ws bs : List Nat) : Packet :=
  ⟨a+b,blocks a ws,blocks 0 bs,rows (a+b) a⟩

/-- The three source fields are group count, capacity and the list
    of weights. No prefix or signature data are part of the packet. -/
def compile (m B : Nat) (ws : List Nat) : Packet :=
  assemble (m*(B+1)) (m*B+ws.length) ws (List.replicate m B)

variable (R : Instance)

def weights := (names R.items).map R.weight

def packet := compile R.groups R.capacity (weights R)

theorem dimensions :
    packet R = assemble R.inputs.length R.outputs.length (weights R)
      ((names R.groups).map fun _ => R.capacity) := by
  simp [packet,compile,weights,R.counts.1,R.counts.2.1,List.map_const']

theorem premise :
    (blocks R.inputs.length (weights R)).map (equation M R.width) = R.D rank := by
  rw [weights,blocks_eq _ _ _ (names_nd _),List.map_map]
  apply List.map_congr_left
  intro t _
  change equation M _ ((R.y t.row 0).val,(R.y t.row t.pos.succ).val) = _
  simp only [equation,variableAt,dif_pos (Fin.isLt _),Instance.premise]

theorem conclusion :
    (blocks 0 ((names R.groups).map fun _ => R.capacity)).map (equation M R.width) =
      R.C rank := by
  rw [blocks_eq _ _ _ (names_nd _),List.map_map]
  apply List.map_congr_left
  intro t _
  simp only [Function.comp_def,ends,Nat.zero_add]
  change equation M _ ((R.h t.row 0).val,(R.h t.row t.pos.succ).val) = _
  simp only [equation,variableAt,dif_pos (Fin.isLt _),Instance.conclusion]

theorem examples :
    (rows R.width R.inputs.length).map (read M R.width) = samples M R := by
  rw [rows,List.map_cons,range_map (row R.width R.inputs.length),List.map_map,samples,probes]
  congr 1
  · funext x
    rw [read,List.getElem?_map,List.getElem?_range x.isLt]
    rfl
  · apply List.map_congr_left
    intro i _
    funext x
    simp only [Function.comp_def,read,row,List.getElem?_map,List.getElem?_range x.isLt,
      Option.map,probe,bits,bit]
    by_cases h : x.val < R.inputs.length
    · rw [if_pos h,if_pos h]
    · rw [if_neg h,if_neg h]

theorem correct : Yes M (packet R) ↔ target M R := by
  rw [dimensions]
  change Plain ((blocks R.inputs.length (weights R)).map (equation M R.width))
    ((blocks 0 ((names R.groups).map fun _ => R.capacity)).map (equation M R.width))
    ((rows R.width R.inputs.length).map (read M R.width)) ↔ _
  rw [premise,conclusion,examples]
  rfl

structure WellFormed (p : Packet) : Prop where
  premise : ∀ e ∈ p.premise, e.1 < p.width ∧ e.2 < p.width
  conclusion : ∀ e ∈ p.conclusion, e.1 < p.width ∧ e.2 < p.width
  width : ∀ r ∈ p.rows, r.length = p.width

theorem valid : WellFormed (packet R) := by
  rw [dimensions]
  constructor
  · simp only [assemble,weights,blocks_eq _ _ _ (names_nd _)]
    intro e he
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp he
    exact ⟨(R.y t.row 0).isLt,(R.y t.row t.pos.succ).isLt⟩
  · simp only [assemble,blocks_eq _ _ _ (names_nd _)]
    intro e he
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp he
    simp only [ends,Nat.zero_add]
    exact ⟨(R.h t.row 0).isLt,(R.h t.row t.pos.succ).isLt⟩
  · intro r hr
    rcases List.mem_cons.mp hr with rfl | hit
    · simp [assemble]
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hit
      simp [row,assemble]

end JCA.BitPins.Emit
