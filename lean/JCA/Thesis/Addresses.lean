import JCA.Thesis.Recognition

/- Compile frozen side moves from the syntax. Neither equality of side
   expressions nor enumeration of ground values is needed. -/
namespace JCA.Thesis

variable {S K X H : Type} {F : Signature S K} {E Y : S → Type}

namespace Term

structure Hit (s : S) (t : Term F E H) where
  expr : E s
  path : Leaf s expr t

def Leaf.address {s : S} {e : E s} {t : Term F E H} : Leaf s e t → List Nat
  | .here j _ _ => [j.val]
  | .child i sub => i.val :: sub.address

theorem Leaf.address_ne {s : S} {e : E s} {t : Term F E H} (p : Leaf s e t) :
    p.address ≠ [] := by cases p <;> simp [address]

theorem Hit.unique {s : S} {t : Term F E H} {a b : Hit s t}
    (eq : a.path.address = b.path.address) : a = b := by
  induction t with
  | hole => cases a.path
  | node k idx args ih =>
    obtain ⟨e,p⟩ := a
    obtain ⟨f,q⟩ := b
    cases p with
    | here j hs he =>
      cases q with
      | here i gs ge =>
        have same := Fin.ext (List.cons.inj eq).1
        subst i
        subst s
        subst f
        subst e
        rfl
      | child i u => exact (u.address_ne (List.cons.inj eq).2.symm).elim
    | child j u =>
      cases q with
      | here i gs ge => exact (u.address_ne (List.cons.inj eq).2).elim
      | child i v =>
        have same := Fin.ext (List.cons.inj eq).1
        subst i
        have recEq := ih j (a := ⟨e,u⟩) (b := ⟨f,v⟩) (List.cons.inj eq).2
        cases recEq
        rfl

variable [DecidableEq S]

def hits (s : S) : (t : Term F E H) → List (Hit s t)
  | .hole _ => []
  | .node k idx args =>
    ((List.ofFn id).filterMap fun j : Fin (F.arity k) =>
      if hs : F.sort k j = s then some ⟨hs ▸ idx j,.here j hs rfl⟩ else none) ++
    ((List.ofFn id).flatMap fun i : Fin (F.rank k) =>
      (hits s (args i)).map fun a => ⟨a.expr,.child i a.path⟩)

theorem hits_complete {s : S} {t : Term F E H} (a : Hit s t) : a ∈ t.hits s := by
  induction t with
  | hole => cases a.path
  | node k idx args ih =>
    rw [hits,List.mem_append]
    obtain ⟨e,p⟩ := a
    cases p with
    | here j hs he =>
      subst s
      subst e
      refine Or.inl (List.mem_filterMap.mpr ⟨j,List.mem_ofFn.mpr ⟨j,rfl⟩,?_⟩)
      simp
    | child i sub =>
      exact Or.inr (List.mem_flatMap.mpr ⟨i,List.mem_ofFn.mpr ⟨i,rfl⟩,
        List.mem_map.mpr ⟨⟨e,sub⟩,ih i _,rfl⟩⟩)

end Term

variable {Q : Prefix X Y} {p : X → Term F E H} {s : S}

def Frozen.name (z : Frozen Q p s) := (Q.types.time z.x,z.path.address)

theorem Frozen.name_unique {a b : Frozen Q p s} (eq : a.name = b.name) : a = b := by
  obtain ⟨x,hx,e,t⟩ := a
  obtain ⟨y,hy,f,u⟩ := b
  have same : x = y := Q.types.distinct (Prod.mk.inj eq).1
  subst y
  have sameHit := Term.Hit.unique (a := ⟨e,t⟩) (b := ⟨f,u⟩) (Prod.mk.inj eq).2
  cases sameHit
  rfl

instance : DecidableEq (Frozen Q p s) :=
  fun a b => if h : a.name = b.name then .isTrue (Frozen.name_unique h)
    else .isFalse (fun eq => h (congrArg Frozen.name eq))

variable (Q p s) [DecidableEq S] [DecidablePred Q.types.input]

def Frozen.list (types : List X) : List (Frozen Q p s) :=
  types.flatMap fun x =>
    if hx : Q.types.input x then []
    else ((p x).hits s).map fun a => ⟨x,hx,a.expr,a.path⟩

theorem Frozen.list_complete {types : List X} (all : ∀ x, x ∈ types) (a : Frozen Q p s) :
    a ∈ Frozen.list Q p s types := by
  obtain ⟨x,hx,e,t⟩ := a
  refine List.mem_flatMap.mpr ⟨x,all x,?_⟩
  rw [dif_neg hx]
  exact List.mem_map.mpr ⟨⟨e,t⟩,Term.hits_complete _,rfl⟩

def Component.moves (types : List X) (side : List (Y s)) : List (Move Q p s) :=
  side.map .inl ++ (Frozen.list Q p s types).map .inr

theorem Component.moves_complete {types : List X} {side : List (Y s)}
    (all : ∀ x, x ∈ types) (allSide : ∀ y, y ∈ side) (a : Move Q p s) :
    a ∈ moves Q p s types side := by
  cases a with
  | inl y => exact List.mem_append_left _ (List.mem_map.mpr ⟨y,allSide y,rfl⟩)
  | inr z =>
    exact List.mem_append_right _ (List.mem_map.mpr ⟨z,Frozen.list_complete Q p s all z,rfl⟩)

end JCA.Thesis

namespace JCA.Thesis

variable {S K X H : Type} {F : Signature S K} {E Y : S → Type}
    (Q : Prefix X Y) (p : X → Term F E H) [DecidablePred Q.types.input]
    [DecidableEq H]

def Prefix.checkFresh (xs : List X) : Bool :=
  xs.all fun u =>
    if Q.types.input u then
      match p u with
      | .hole h =>
        xs.all fun x => decide (Q.types.time x < Q.types.time u → h ∉ (p x).names)
      | .node .. => false
    else true

theorem Prefix.checkFresh_spec {xs : List X} (cover : ∀ x, x ∈ xs) :
    Q.checkFresh p xs = true ↔ Q.Fresh p := by
  rw [checkFresh,List.all_eq_true]
  constructor
  · intro h u hu
    have ok := h u (cover u)
    rw [if_pos hu] at ok
    cases eq : p u with
    | node => rw [eq] at ok; contradiction
    | hole name =>
      rw [eq] at ok
      exact ⟨name,rfl,fun x lt occ =>
        of_decide_eq_true (List.all_eq_true.mp ok x (cover x)) lt (Term.mem_names.mpr occ)⟩
  · intro h u _
    split
    · rename_i hu
      obtain ⟨name,eq,early⟩ := h u hu
      rw [eq]
      exact List.all_eq_true.mpr (fun x _ => decide_eq_true
        (fun lt mem => early x lt (Term.mem_names.mp mem)))
    · rfl

namespace Schedule
variable {I A : Type} (q : Schedule I) [DecidablePred q.input] [DecidableEq I]

private theorem at_index {xs : List I} {i : I} (mem : i ∈ xs) :
    xs[xs.idxOf i]? = some i := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    by_cases h : x = i
    · subst x; simp
    · have ne : (x == i) = false := by simpa
      simp [List.idxOf_cons,ne,ih ((List.mem_cons.mp mem).resolve_left (Ne.symm h))]

/-- Tied outputs are ordered by their names and precede any input at
    the same time. Thus none can see a simultaneous input. -/
def block (i : I) := 2 * q.time i + (if q.input i then 1 else 0)

def linear (xs : List I) : Schedule I where
  input := q.input
  time i := q.block i * xs.length + xs.idxOf i

theorem earlier {xs : List I} {i j : I} (mem : i ∈ xs) (lt : q.block i < q.block j) :
    (q.linear xs).time i < (q.linear xs).time j := by
  have bound := Nat.mul_le_mul_right xs.length lt
  rw [Nat.succ_mul] at bound
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (List.idxOf_lt_length mem) _)
    (Nat.le_trans bound (Nat.le_add_right _ _))

theorem distinct {xs : List I} (cover : ∀ i, i ∈ xs) {i j : I}
    (eq : (q.linear xs).time i = (q.linear xs).time j) : i = j := by
  rcases Nat.lt_trichotomy (q.block i) (q.block j) with lt | same | gt
  · exact (Nat.ne_of_lt (q.earlier (cover i) lt) eq).elim
  · simp only [linear,same,Nat.add_left_cancel_iff] at eq
    have h := at_index (cover i)
    rw [eq,at_index (cover j)] at h
    exact (Option.some.inj h).symm
  · exact (Nat.ne_of_lt (q.earlier (cover j) gt) eq.symm).elim

theorem linear_iff {xs : List I} (cover : ∀ i, i ∈ xs) (P : (I → A) → Prop) :
    q.Wins P ↔ (q.linear xs).Wins P := by
  apply q.reorder (p := q.linear xs) (fun _ => Iff.rfl)
  intro i j hi hj
  have bi : q.block i = 2 * q.time i + 1 := by simp [block,hi]
  have bj : q.block j = 2 * q.time j := by simp [block,hj]
  constructor
  · intro lt; exact q.earlier (cover i) (by omega)
  · intro lt
    apply Nat.lt_of_not_ge
    intro ge
    exact Nat.not_lt_of_ge (Nat.le_of_lt (q.earlier (cover j) (i := j) (j := i) (by omega))) lt

end Schedule
end JCA.Thesis
