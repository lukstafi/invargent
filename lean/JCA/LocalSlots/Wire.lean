import JCA.LocalSlots.Hidden

namespace JCA.LocalSlots
open Programs Pattern Branching

variable {S X Y H Z : Type} {r : S → Nat}

/-- A fixed alphabet for storing schemes. T and the Eᵢ may have
    different arities in the program that reuses a stored scheme. -/
def wire (r : S → Nat) : S ⊕ Bool → Nat
  | .inl s => r s
  | .inr b => Binary.Signature.arity b

def stock (r : S → Nat) : Frames Binary.Signature.arity (wire r) where
  frame b := node (.inr b) hole

variable (P : Program r X) (M : Program r Y)

def save : Frames P.rank (wire r) where
  frame
    | .original s => node (.inl s) hole
    | .tag | .field _ | .result | .arrow => (stock r).term (list hole)

def load : Frames (wire r) M.rank where
  frame
    | .inl s => node (.original s) hole
    | .inr false => node .result hole
    | .inr true => node .arrow hole

theorem keep {T : Type} {k : T → Nat} (F : Frames r k) (ok : F.Keeps)
    {t : Pattern r H} {y : H} (o : occurs y t) : occurs y (F.term t) := by
  induction t with
  | hole => exact o
  | node s args ih =>
    obtain ⟨i,h⟩ := o
    rw [Frames.term,occurs_sub]
    exact ⟨i,ok s i,ih i h⟩

def through : Frames P.rank M.rank where
  frame s := (load M).term ((save P).frame s)

theorem stored (p : P.Term H) :
    (through P M).term p = (load M).term ((save P).term p) := by
  induction p with
  | hole => rfl
  | node s args ih =>
    rw [Frames.term,Frames.term,← Frames.sub_term]
    exact congrArg (fun f => ((through P M).frame s).sub f) (funext ih)

theorem faithful : (through P M).Keeps := by
  have k : (load M).Keeps := by
    rintro (s|(_|_)) i <;> exact ⟨i,rfl⟩
  intro s i
  apply keep (load M) k
  cases s with
  | original s => exact ⟨i,rfl⟩
  | tag | field | result | arrow =>
    exact keep (stock r) (fun _ i => ⟨i,rfl⟩) (occurs_list hole i rfl)

theorem unchanged (p : Pattern r H) :
    (through P M).term (P.extend.term p) = M.extend.term p := by
  induction p with
  | hole => rfl
  | node s args ih =>
    simp only [through,Program.extend,Frames.term,sub,load,save] at *
    exact congrArg _ (funext ih)

end JCA.LocalSlots
