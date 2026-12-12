import JCA.Partition.Blocks

namespace JCA.Partition
open Pattern

/-- The reduction also applies to arbitrary lists of positive weights
    with the right total. Size is measured with weights in unary. -/
structure Instance where
  groups : Nat
  capacity : Nat
  items : Nat
  weight : Fin items → Nat
  positive : ∀ i, 0 < weight i
  total : ((names items).map weight).sum = groups * capacity

namespace Instance
variable (R : Instance)

abbrev Group := Fin R.groups
abbrev Item := Fin R.items
abbrev Token := Slot R.weight
abbrev Step := Slot (fun _ : R.Group => R.capacity)
abbrev Input := Slot (fun _ : R.Group => R.capacity + 1)
abbrev Output := Slot (fun i : R.Item => R.weight i + 1)

def inputs : List R.Input := slots _
def outputs : List R.Output := slots _
def tokens : List R.Token := slots _
def steps : List R.Step := slots _

theorem counts :
    R.inputs.length = R.groups * (R.capacity + 1) ∧
    R.outputs.length = R.groups * R.capacity + R.items ∧
    R.tokens.length = R.groups * R.capacity ∧ R.steps.length = R.groups * R.capacity := by
  exact ⟨rectangle_size _ _, (extra_size R.weight).trans (congrArg (· + R.items) R.total),
    (slots_size R.weight).trans R.total, rectangle_size _ _⟩

def width := R.inputs.length + R.outputs.length
abbrev Var := Fin R.width
def U (x : R.Var) := x.val < R.inputs.length

def input (h : R.Input) : R.Var :=
  ⟨R.inputs.idxOf h, Nat.lt_of_lt_of_le (List.idxOf_lt_length (mem_slots h))
    (Nat.le_add_right _ _)⟩

def output (y : R.Output) : R.Var :=
  ⟨R.inputs.length + R.outputs.idxOf y, Nat.add_lt_add_left (List.idxOf_lt_length (mem_slots y)) _⟩

theorem input_inj {p q : R.Input} (eq : R.input p = R.input q) : p = q :=
  index_inj (mem_slots p) (mem_slots q) (congrArg Fin.val eq)

theorem output_inj {p q : R.Output} (eq : R.output p = R.output q) : p = q :=
  index_inj (mem_slots p) (mem_slots q) (Nat.add_left_cancel (congrArg Fin.val eq))

@[simp] theorem universal (h : R.Input) : R.U (R.input h) :=
  List.idxOf_lt_length (mem_slots h)

@[simp] theorem existential (y : R.Output) : ¬ R.U (R.output y) :=
  Nat.not_lt_of_ge (Nat.le_add_right _ _)

theorem prior (h : R.Input) (y : R.Output) : R.input h < R.output y :=
  Nat.lt_of_lt_of_le (R.universal h) (Nat.le_add_right _ _)

theorem prefix_shape (x : R.Var) :
    (R.U x ↔ ∃ h, R.input h = x) ∧ (¬R.U x ↔ ∃ y, R.output y = x) := by
  constructor
  · constructor
    · intro lt
      exact ⟨R.inputs[x.val]'lt, Fin.ext (index_at (slots_nd _) _ lt)⟩
    · rintro ⟨h,rfl⟩; exact R.universal h
  · constructor
    · intro late
      have ge := Nat.le_of_not_gt (show ¬ x.val < R.inputs.length from late)
      have top : x.val < R.inputs.length + R.outputs.length := x.isLt
      have lt : x.val - R.inputs.length < R.outputs.length := by omega
      exact ⟨R.outputs[x.val-R.inputs.length]'lt, Fin.ext
        ((congrArg (R.inputs.length + ·) (index_at (slots_nd _) _ lt)).trans
          (Nat.add_sub_of_le ge))⟩
    · rintro ⟨y,rfl⟩; exact R.existential y

def h (j : R.Group) (s : Fin (R.capacity + 1)) := R.input ⟨j,s⟩
def y (i : R.Item) (t : Fin (R.weight i + 1)) := R.output ⟨i,t⟩

theorem h_inj {i j : R.Group} {t s : Fin (R.capacity+1)}
    (eq : R.h i t = R.h j s) : i = j ∧ t = s := by
  have same := R.input_inj eq
  cases same; exact ⟨rfl,rfl⟩

variable {S : Type} (rank : S → Nat)

def premise (t : R.Token) : Eqn rank R.Var :=
  ⟨hole (R.y t.row 0), hole (R.y t.row t.pos.succ)⟩

def conclusion (s : R.Step) : Eqn rank R.Var :=
  ⟨hole (R.h s.row 0), hole (R.h s.row s.pos.succ)⟩

def D := R.tokens.map (R.premise rank)
def C := R.steps.map (R.conclusion rank)

def Target := HasPrefixAnswer R.U (fun _ : Unit => R.D rank) (fun _ => R.C rank)

theorem size :
    R.width = R.groups * (R.capacity+1) + R.groups * R.capacity + R.items ∧
    (R.D rank).length = R.groups * R.capacity ∧
    (R.C rank).length = R.groups * R.capacity := by
  obtain ⟨a,b,c,d⟩ := R.counts
  simp [width,D,C,a,b,c,d,Nat.add_assoc]

theorem no_symbols {e : Eqn rank R.Var} (mem : e ∈ R.D rank ∨ e ∈ R.C rank) :
    ∃ p q, e = ⟨hole p,hole q⟩ := by
  rcases mem with h | h <;> obtain ⟨_,_,rfl⟩ := List.mem_map.mp h <;> exact ⟨_,_,rfl⟩

end Instance
end JCA.Partition
