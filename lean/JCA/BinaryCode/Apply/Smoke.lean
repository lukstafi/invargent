import JCA.BinaryCode.Apply.Instance

/- Inspect the emitted syntax directly. This reader does not invoke the
   semantic decoder, which must handle arbitrary infinite trees. -/
namespace JCA.BinaryCode.Emitted
open RationalReplay

variable {S X : Type} {r : S → Nat}

def peel : Term X → Option (Term X)
  | .node true a =>
    match a ⟨0,by decide⟩ with
    | .node true label =>
      match label ⟨0,by decide⟩ with
      | .node false _ =>
        match a ⟨1,by decide⟩ with
        | .node true pair => some (pair ⟨1,by decide⟩)
        | _ => none
      | _ => none
    | _ => none
  | _ => none

def depth : Nat → Term X → Nat
  | 0,_ => 0
  | n+1,t => match peel t with
    | some u => depth n u + 1
    | none => 0

theorem depth_wrap (k m n : Nat) (t : Term X) (last : peel t = none) (bound : n ≤ m) :
    depth m (syn.wrap k n t) = n := by
  induction n generalizing k m with
  | zero => cases m <;> simp [depth,Ops.wrap,last]
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      change depth m (syn.wrap (k+1) n t) + 1 = _
      rw [ih _ _ (by omega)]

theorem term_depth (K : Code r) (f : S) (args : Fin (r f) → Pattern r X) :
    depth K.size (K.term (.node f args)) = if K.stop f then K.tag f else K.size := by
  rw [Code.term,Code.node]
  split
  · exact depth_wrap _ _ _ _ rfl (Nat.le_of_lt (K.small f))
  · exact depth_wrap _ _ _ _ rfl (Nat.le_refl _)

theorem pin_depth (K : Code r) (p q : Pin r X) :
    depth K.size (K.pin p q).term = if K.stop p.head then 0 else K.size - K.tag q.head := by
  rw [Code.pin,Code.asPin_endpoint,Code.endpoint]
  split
  · cases K.size <;> rfl
  · exact depth_wrap _ _ _ _ rfl (Nat.sub_le _ _)

open RationalTrees RationalWire

def xs : Binary.Cover Unit := ⟨[()],by simp⟩
def monitor : Monitor Unit := ⟨(),false,false⟩
def probe : Slots Unit Empty := .inr (monitor,.tag 0 0 (Or.inl (Or.inl rfl)))
def originalPins : Bool → PinsFor Unit Empty := fun _ => Empty.elim

/-- Number the full alphabet of a single watched coordinate and compile
    one of its actual monitor ports. Compare the two pin suffixes with
    the full encodings restored by the shared prefix. -/
def inspect : List Nat :=
  let K := scheme xs
  let l := side originalPins false probe
  let u := side originalPins true probe
  [K.size,K.tag l.head,K.tag u.head,
   depth K.size (K.pin l u).term,depth K.size (K.pin u l).term,
   depth K.size (K.term l.term),depth K.size (K.term u.term)]

/-- info: [389, 6, 54, 0, 383, 6, 389] -/
#guard_msgs in
#eval inspect

end JCA.BinaryCode.Emitted
