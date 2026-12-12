import JCA.OffsetRun.Dial
import JCA.GroupRun.Loop

namespace JCA.OffsetRun
open Offsets GroupRun.Loop
open Words (Signature step spell)
variable {S X : Type} {rank : S → Nat} {n : Nat} (s : Signature rank)

/-- Each step stores an already computed child and a unary node. The
    implementation never constructs a separate replicated letter list. -/
def powerRun (k : Nat) (p : Pattern rank X) :
    DAG.Run (spell (power s k) p) (budget k 2) :=
  (run (n := k) (fun _ => step s.g) p (d := 2)
    (fun _ q => ⟨step s.g q,2,rfl,Nat.le_refl _⟩)).change (by
      suffices ∀ j h, iterate (n := k) (fun _ => step s.g) p j h =
          spell (power s j) p from this k _
      intro j
      induction j with
      | zero => intro; rfl
      | succ j ih =>
        intro h
        rw [iterate,ih,power,power,List.replicate_succ]
        rfl)

theorem sub_spell (w : List (Words.Letter rank)) (t : Pattern rank (Wire n)) :
    (spell w t).sub var = spell w (t.sub var) := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [spell,Pattern.sub,step,ih]

inductive Layer
  | meet | pins | up | down

def cellBy (w : Labels n) (l : Layer) (i : Fin n) (j : Port n) : Eqn rank (Wire n) :=
  match l with
  | .meet => ⟨.hole (.copy i j),.hole (.z i)⟩
  | .pins => ⟨.hole (.marker i j),Pattern.lift s.base⟩
  | .up => ⟨.hole (.marker i j),spell (power s (w i j)) (.hole (.h i))⟩
  | .down => ⟨.hole (.copy i j),spell (power s (w i j)) (.hole (.y i))⟩

abbrev cell (l : Layer) (i : Fin n) (j : Port n) := cellBy s tag l i j

def charge (cap : Nat) := budget cap 2 + 48
abbrev cellCost (n : Nat) := charge (peak n)
variable (key : Key) {cap : Nat}

/-- The fixed fee includes dispatch, index, span, radix and tag
    arithmetic, two coordinate placements, holes and the equation.
    Only the two tagged layers pay for constructing the unary chain. -/
def emitCell (le : ∀ i j, key.value (n := n) i j ≤ cap) (l : Layer) (i : Fin n) (j : Port n) :
    DAG.Run (number (cellBy s key.value l i j)) (charge cap) :=
  match l with
  | .meet => ⟨⟨var (.copy i j),var (.z i)⟩,48,rfl,Nat.le_add_left ..⟩
  | .pins => ⟨⟨var (.marker i j),Pattern.lift s.base⟩,48,
      by simp [cellBy,number,Eqn.map,Pattern.sub,var],Nat.le_add_left ..⟩
  | .up =>
    let r := powerRun s (key.value i j) (var (.h i))
    ⟨⟨var (.marker i j),r.result⟩,r.ticks+48,
      by rw [r.correct]; simp [cellBy,number,Eqn.map,sub_spell,Pattern.sub,var],
      Nat.add_le_add_right (Nat.le_trans r.bound (mono (le i j) (Nat.le_refl _))) _⟩
  | .down =>
    let r := powerRun s (key.value i j) (var (.y i))
    ⟨⟨var (.copy i j),r.result⟩,r.ticks+48,
      by rw [r.correct]; simp [cellBy,number,Eqn.map,sub_spell,Pattern.sub,var],
      Nat.add_le_add_right (Nat.le_trans r.bound (mono (le i j) (Nat.le_refl _))) _⟩

abbrev cellRun (l : Layer) (i : Fin n) (j : Port n) : DAG.Run (number (cell s l i j)) (cellCost n) :=
  emitCell s .original tag_le l i j

def layerCost (n cap : Nat) := budget n (budget (count n) (charge cap + 1)) + 32
abbrev gridCost (n : Nat) := layerCost n (peak n)

/-- Traverse a rectangular layer directly onto its final tail. The
    fixed charge includes the scalar count and loop budget arithmetic
    that strict compilation can retain even for an empty layer. -/
def emitLayer (le : ∀ i j, key.value (n := n) i j ≤ cap) (l : Layer) (tail : Row rank n) :
    DAG.Run (indexed (grid (cellBy s key.value l)) ++ tail) (layerCost n cap) :=
  let f := fun i : Fin n => fun j : Port n => number (cellBy s key.value l i j)
  let r := flatOnto (n := n) (fun i => (LowerRun.indices (count n)).map (f i))
    (fun i t => mapOnto (f i) (emitCell s key le l i) t) tail
  (LowerRun.Meter.step r id 32).change (by
    simp [indexed,grid,List.map_flatMap,Function.comp_def,f])

abbrev gridRun (l : Layer) (n : Nat) (tail : Row rank n) :
    DAG.Run (indexed (grid (cell s l)) ++ tail) (gridCost n) :=
  emitLayer s .original tag_le l tail

end JCA.OffsetRun
