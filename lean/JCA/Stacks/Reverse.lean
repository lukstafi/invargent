import JCA.Stacks.Block

namespace JCA.Stacks.Block
variable {S : Type}

def undo : Counter.Move → Counter.Move
  | .stay => .stay
  | .inc => .dec
  | .dec => .inc
  | .zero => .zero

def flip (e : Counter.Edge S) : Counter.Edge S :=
  ⟨e.tgt,e.src,undo e.a,undo e.b,undo e.c⟩

theorem undo_step (op : Counter.Move) (n m : Nat) : (undo op).Step n m ↔ op.Step m n := by
  cases op <;> simp only [undo,Counter.Move.Step]
  · exact eq_comm
  · exact and_comm

theorem flip_step (e : Counter.Edge S) (x y : Counter.Config S) :
    (flip e).Step x y ↔ e.Step y x := by
  simp only [Counter.Edge.Step,flip,undo_step]
  rw [and_left_comm]

variable {M : List (Counter.Edge S)} {x y : Counter.Config S}

theorem reverse_step : Counter.Step (M.map flip) y x ↔ Counter.Step M x y := by
  constructor
  · rintro ⟨f,m,h⟩
    obtain ⟨e,mem,rfl⟩ := List.mem_map.mp m
    exact ⟨e,mem,(flip_step ..).mp h⟩
  · rintro ⟨e,m,h⟩
    exact ⟨_,List.mem_map.mpr ⟨e,m,rfl⟩,(flip_step ..).mpr h⟩

theorem reverse (h : Counter.Run M x y) : Counter.Run (M.map flip) y x := by
  induction h with
  | refl => exact .refl _
  | cons step _ ih => exact ih.trans (.cons (reverse_step.mpr step) (.refl _))

end JCA.Stacks.Block
