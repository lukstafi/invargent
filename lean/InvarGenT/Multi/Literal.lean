import InvarGenT.Multi.Frontier
import InvarGenT.Multi.Prime

namespace InvarGenT.Lattice.Multi

inductive Literal (p : Order) where
  | gen (i : Fin p.k)
  | name (x : Name)
deriving DecidableEq, Repr

namespace Literal
variable {p : Order}

def term : Literal p → Tree p
  | .gen i => .gen i
  | .name x => .name x

def read (v : Point p) (l : Literal p) := v.val l.term

def language (p : Order) (s : List Name) : List (Literal p) :=
  (Search.generators p).map gen ++ s.map name

theorem gen_mem (s : List Name) (i : Fin p.k) : gen i ∈ language p s :=
  List.mem_append_left _ (List.mem_map.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,rfl⟩)

theorem name_mem (s : List Name) (x : Name) (m : x ∈ s) : name x ∈ language p s :=
  List.mem_append_right _ (List.mem_map.mpr ⟨_,m,rfl⟩)

theorem in_scope {s : List Name} {a : Literal p} (m : a ∈ language p s) : a.term.InScope s := by
  rcases List.mem_append.mp m with left | right
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp left
    simp [term,Tree.InScope,Tree.reads]
  · obtain ⟨x,mx,rfl⟩ := List.mem_map.mp right
    simp [term,Tree.InScope,Tree.reads,mx]

def cmp : Literal p → Literal p → Bool
  | .gen i, .gen j => p.le i j
  | .name x, .name y => x == y
  | _, _ => false

def direct (p : Order) : Relation (Literal p) where
  le := cmp
  refl := by
    intro x
    cases x with
    | gen i => exact p.refl i i.isLt
    | name x => simp [cmp]
  trans := by
    intro x y z a b
    cases x <;> cases y <;> cases z <;> simp [cmp] at *
    · exact p.trans _ (Fin.isLt _) _ (Fin.isLt _) _ (Fin.isLt _) a b
    · exact a.trans b

/-- In a meet, x ≤ y makes y redundant. In a join it makes x redundant. -/
def order (p : Order) (b : Bool) := if b then direct p else (direct p).reverse

theorem implies {x y : Literal p} (h : cmp x y) (v : Point p) : x.read v → y.read v := by
  cases x <;> cases y <;> simp [cmp] at h
  · exact v.w.property _ _ h
  · subst_vars; exact id

theorem move {b : Bool} {x y : Literal p} (h : (order p b).le x y) (v : Point p)
    (bit : x.read v = b) : y.read v = b := by
  cases b with
  | true => exact implies h v bit
  | false => exact Bool.eq_false_iff.mpr fun yes => Bool.eq_false_iff.mp bit (implies h v yes)

def force (b : Bool) (xs : List (Literal p)) (y : Literal p) :=
  let hit := xs.any fun x => (order p b).le x y
  if b then hit else !hit

theorem force_iff (b : Bool) (xs : List (Literal p)) (y : Literal p) :
    force b xs y = b ↔ ∃ x ∈ xs, (order p b).le x y := by
  cases b <;> simp [force]

theorem forced_up (b : Bool) (xs : List (Literal p)) (x y : Literal p)
    (h : cmp x y) : force b xs x → force b xs y := by
  cases b with
  | true =>
    intro yes
    obtain ⟨_,m,bit⟩ := (force_iff ..).mp yes
    exact (force_iff ..).mpr ⟨_,m,(order p true).trans bit h⟩
  | false =>
    intro yes
    cases eq : force false xs y with
    | true => rfl
    | false =>
      obtain ⟨_,m,bit⟩ := (force_iff ..).mp eq
      have no := (force_iff false xs x).mpr ⟨_,m,(order p false).trans bit h⟩
      rw [no] at yes
      contradiction

/-- Least point satisfying a conjunction (b = true), or greatest point
    falsifying a disjunction (b = false). -/
def corner (b : Bool) (xs : List (Literal p)) : Point p where
  w := ⟨bits p.k (fun i => if h : i < p.k then force b xs (.gen ⟨i,h⟩) else false), by
    intro i j le
    simp only [read_bits i.isLt,read_bits j.isLt,dif_pos i.isLt,dif_pos j.isLt]
    exact forced_up b xs (.gen i) (.gen j) le⟩
  env x := force b xs (.name x)

theorem corner_iff (b : Bool) (xs : List (Literal p)) (y : Literal p) :
    y.read (corner b xs) = b ↔ ∃ x ∈ xs, (order p b).le x y := by
  rw [← force_iff]
  cases y with
  | name => rfl
  | gen i => simp [read,term,Point.val,Point.atBit,Tree.eval,corner,i.isLt]

end Literal
end InvarGenT.Lattice.Multi
