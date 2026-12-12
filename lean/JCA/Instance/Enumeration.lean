import JCA.Rows

/- FSCD Appendix B. Enumerate the finite support of both rows.
   A repeated symbol in a cover receives the same tag each time. -/
namespace JCA.Binary
open BinaryJCA.OneConstant

structure Cover (X : Type) where
  items : List X
  complete : ∀ x, x ∈ items

namespace Cover

variable {X Y : Type}

def sum (xs : Cover X) (ys : Cover Y) : Cover (X ⊕ Y) where
  items := xs.items.map .inl ++ ys.items.map .inr
  complete
    | .inl x => List.mem_append_left _ (List.mem_map.mpr ⟨x,xs.complete x,rfl⟩)
    | .inr y => List.mem_append_right _ (List.mem_map.mpr ⟨y,ys.complete y,rfl⟩)

def both (xs : Cover X) : Cover (X × Bool) where
  items := xs.items.flatMap fun x => [(x,false),(x,true)]
  complete := by
    rintro ⟨x,b⟩
    apply List.mem_flatMap.mpr
    exact ⟨x, xs.complete x, by cases b <;> simp⟩

variable [DecidableEq X] (xs : Cover X)

def number (x : X) := xs.items.idxOf x

theorem number_lt (x : X) : xs.number x < xs.items.length :=
  List.idxOf_lt_length (xs.complete x)

private theorem recover_index {items : List X} {x : X} (mem : x ∈ items) :
    items[items.idxOf x]? = some x := by
  induction items with
  | nil => contradiction
  | cons a rest ih =>
    by_cases same : a = x
    · subst x; simp
    · have tail := (List.mem_cons.mp mem).resolve_left (Ne.symm same)
      have different : (a == x) = false := by simpa using same
      simp [List.idxOf_cons, different, ih tail]

def position (x : X) : Fin xs.items.length := ⟨xs.number x,xs.number_lt x⟩

@[simp] theorem get_position (x : X) : xs.items.get (xs.position x) = x := by
  have h := recover_index (xs.complete x)
  rw [List.getElem?_eq_getElem (List.idxOf_lt_length (xs.complete x))] at h
  exact Option.some.inj h

theorem number_inj {x y : X} (eq : xs.number x = xs.number y) : x = y := by
  have hx := recover_index (xs.complete x)
  unfold number at eq
  rw [eq, recover_index (xs.complete y)] at hx
  exact (Option.some.inj hx).symm

end Cover

/-- Tags 0 through k belong to the wrappers. Original symbols and list
    constructors receive tags above those k+1 reserved tags. -/
def layout {G I : Type} [DecidableEq G] [DecidableEq I]
    (letters : Cover G) (goals : Cover I) (arity : G → Nat) (k : Nat) :
    Layout (G ⊕ I) where
  m := k + 1
  positive := Nat.zero_lt_succ _
  bound := k + 1 + (letters.sum goals).items.length
  letters := (letters.sum goals).items
  complete := (letters.sum goals).complete
  tag g := k + 1 + (letters.sum goals).number g
  disjoint _ := Nat.le_add_right _ _
  small g := Nat.add_lt_add_left ((letters.sum goals).number_lt g) _
  unique h := (letters.sum goals).number_inj (Nat.add_left_cancel h)
  arity := Sum.elim arity fun _ => 2
  room := Nat.le_add_right _ _

theorem layout_exists {G I : Type} (letters : Cover G) (goals : Cover I)
    (arity : G → Nat) (k : Nat) :
    ∃ L : Layout (G ⊕ I), L.m = k+1 ∧ rank L = arity ∧ ∀ i, L.arity (.inr i) = 2 := by
  classical
  exact ⟨layout letters goals arity k,rfl,rfl,fun _ => rfl⟩

namespace Problem

variable {G I H : Type} {L : Layout (G ⊕ I)}

abbrev Var (R : Problem L H) := Coord H I ⊕ R.Slot

/-- The hypotheses are already numbered by the source problem. Deciding
    membership in each finite set suffices to enumerate all uses. -/
structure Index (R : Problem L H) where
  goals : Cover I
  data : Cover H
  checks : ∀ i, DecidablePred (R.member i)

/-- An existing layout already contains every goal as a fresh list letter. -/
def goalCover (L : Layout (G ⊕ I)) : Cover I where
  items := L.letters.filterMap (Sum.elim (fun _ => none) some)
  complete i := List.mem_filterMap.mpr ⟨.inr i,L.complete _,rfl⟩

namespace Index

variable {R : Problem L H} (E : R.Index)

def coords : Cover (Coord H I) := E.data.sum E.goals.both

def hypotheses (i : I) (k : Nat) : List (R.Use i) :=
  letI := E.checks i k
  if h : R.member i k then [.hyp k h false,.hyp k h true] else []

def uses (i : I) : Cover (R.Use i) where
  items := .last :: (List.range L.m).flatMap (E.hypotheses i)
  complete := by
    intro u
    cases u with
    | last => exact .head _
    | hyp k h b =>
      apply List.mem_cons_of_mem
      apply List.mem_flatMap.mpr
      refine ⟨k, List.mem_range.mpr (R.range _ _ h).2, ?_⟩
      cases b <;> simp [hypotheses, h]

def edges : Cover R.Edge where
  items := E.goals.items.flatMap fun i => (E.uses i).items.map (Sigma.mk i)
  complete := by
    rintro ⟨i,u⟩
    exact List.mem_flatMap.mpr ⟨i,E.goals.complete i,
      List.mem_map.mpr ⟨u,(E.uses i).complete u,rfl⟩⟩

def slots : Cover R.Slot where
  items := E.edges.both.items.map fun p => ⟨p.1.1,p.1.2,p.2⟩
  complete := by
    rintro ⟨i,u,b⟩
    exact List.mem_map.mpr ⟨(⟨i,u⟩,b),E.edges.both.complete _,rfl⟩

def variables : Cover R.Var := E.coords.sum E.slots

end Index
end Problem
end JCA.Binary
