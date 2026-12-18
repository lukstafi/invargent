import JCA.Designated.Enriched
import JCA.Designated.ProbeRoots

namespace JCA.Designated.Tracks.Binary
open JCA.Binary (Cover)

variable {S B A D : Type} {r : S → Nat} {R : Bool → Rules r}

structure Table (R : Bool → Rules r) (B : Type) where
  marks : Cover (Marker R B)
  symbols : Cover (Ordinary S B)

namespace Table
variable (C : Table R B)

def offset := C.marks.items.length + 5
def last := C.offset + C.symbols.items.length - 1
def limit := C.symbols.items.foldr (fun g n => max (arity r g) n) 3

theorem room (g : Ordinary S B) : arity r g ≤ C.limit := by
  have aux (xs : List (Ordinary S B)) (m : g ∈ xs) :
      arity r g ≤ xs.foldr (fun h n => max (arity r h) n) 3 := by
    induction xs with
    | nil => contradiction
    | cons x xs ih =>
      rcases List.mem_cons.mp m with rfl|h
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)
  exact aux _ (C.symbols.complete g)

end Table

/-- A pending application already stores the assembled payload. Only
    an atom to its left can make the application readable. -/
inductive State (A : Type) where
  | atom
  | tag (i : Nat)
  | flag
  | box (x : A)
  | obj (x : A)
  | seq (xs : List A)
  | pending (x : A)
  | bad

def State.map (h : A → D) : State A → State D
  | .atom => .atom
  | .tag i => .tag i
  | .flag => .flag
  | .box x => .box (h x)
  | .obj x => .obj (h x)
  | .seq xs => .seq (xs.map h)
  | .pending x => .pending (h x)
  | .bad => .bad

abbrev Ops (R : Bool → Rules r) (B A : Type) :=
  (g : Letter R B) → (Fin (native R B g) → A) → A

variable (C : Table R B) (op : Ops R B A)

def read : State A → A
  | .obj x => x
  | _ => op (.inr .junk) Fin.elim0

def marker (i : Nat) : State A :=
  if h : i < C.marks.items.length then .obj (op (.inl (C.marks.items.get ⟨i,h⟩)) Fin.elim0)
  else .bad

def assemble (g : Ordinary S B) (xs : List A) : State A :=
  if len : xs.length = arity r g then
    .pending (op (.inr g) fun j => xs.get ⟨j.val,by rw [len]; exact j.isLt⟩)
  else .bad

def applyTag (i : Nat) (xs : List A) : State A :=
  if ok : C.offset ≤ i ∧ i-C.offset < C.symbols.items.length then
    assemble op (C.symbols.items.get ⟨i-C.offset,ok.2⟩) xs
  else .bad

def prepend (x : A) (xs : List A) : State A :=
  if xs.length < C.limit then .seq (x :: xs) else .bad

def step : State A → State A → State A
  | .atom, .atom => .tag 0
  | .atom, .pending x => .obj x
  | .tag i, .atom => if i < C.last then .tag (i+1) else .bad
  | .tag i, .tag j =>
    if j = 0 then marker C op i else
    if j = 1 then applyTag C op i [] else
    if i = 0 ∧ j = 2 then .flag else .bad
  | .tag i, .seq xs => applyTag C op i xs
  | .flag, q => .box (read op q)
  | .box x, .tag j => if j = 1 then prepend C x [] else .bad
  | .box x, .seq xs => prepend C x xs
  | _, _ => .bad

variable {op} {op' : Ops R B D} {h : A → D}

def Hom (op : Ops R B A) (op' : Ops R B D) (h : A → D) :=
  ∀ g xs, h (op g xs) = op' g (fun i => h (xs i))

variable (law : Hom op op' h)
include law

theorem map_null (g : Letter R B) (e : native R B g = 0) (a : Fin (native R B g) → A)
    (b : Fin (native R B g) → D) : h (op g a) = op' g b := by
  rw [law]
  congr 1; funext i; have := i.isLt; omega

theorem map_read (q : State A) : read op' (q.map h) = h (read op q) := by
  cases q <;> first | rfl | exact (map_null law (.inr .junk) rfl _ _).symm

theorem map_marker (i) : (marker C op i).map h = marker C op' i := by
  unfold marker
  split
  · exact congrArg State.obj (map_null law _ rfl _ _)
  · rfl

theorem map_apply (i) (xs : List A) :
    (applyTag C op i xs).map h = applyTag C op' i (xs.map h) := by
  simp only [applyTag,assemble,List.length_map]
  split
  · split
    · simp only [State.map,List.get_eq_getElem,List.getElem_map]
      rw [law]
    · rfl
  · rfl

omit law in
theorem map_prepend (x : A) (xs) :
    (prepend C x xs).map h = prepend C (h x) (xs.map h) := by
  simp only [prepend,List.length_map]
  split <;> rfl

/-- Every branch depends only on the two states, tag indices and list
    lengths. Interpreting the payloads leaves those decisions unchanged. -/
theorem map_step (x y : State A) :
    (step C op x y).map h = step C op' (x.map h) (y.map h) := by
  cases x with
  | flag => exact congrArg State.box (map_read law y).symm
  | tag i =>
    cases y with
    | atom => by_cases l : i < C.last <;> simp [step,State.map,l]
    | tag j =>
      by_cases z : j = 0
      · subst j; exact map_marker C law i
      by_cases o : j = 1
      · subst j; exact map_apply C law i []
      by_cases k : i = 0 ∧ j = 2 <;> simp [step,State.map,z,o,k]
    | seq xs => exact map_apply C law i xs
    | _ => rfl
  | box x =>
    cases y with
    | tag j =>
      by_cases o : j = 1
      · subst j; exact map_prepend C x []
      · simp [State.map,step,o]
    | seq xs => exact map_prepend C x xs
    | _ => rfl
  | _ => cases y <;> rfl

end JCA.Designated.Tracks.Binary
