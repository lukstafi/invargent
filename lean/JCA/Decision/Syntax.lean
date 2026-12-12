import JCA.Decision.Generate

namespace JCA.Decision.Syntax
open Pattern Certificate

/-- Untyped external syntax. Variables and ranked symbols have separate
    number spaces, both starting at zero. -/
inductive Expr where
  | var (name : Nat)
  | app (symbol : Nat) (args : List Expr)
deriving Repr

abbrev Row := List (Expr × Expr)

variable {m n : Nat} {rank : Fin m → Nat}

def render : Term rank n → Expr
  | .hole x => .var x.val
  | .node g args => .app g.val (List.ofFn fun i => render (args i))

def read (rank : Fin m → Nat) (n : Nat) : Expr → Option (Term rank n)
  | .var x => if h : x < n then some (hole ⟨x,h⟩) else none
  | .app g args =>
    if h : g < m then
      let s : Fin m := ⟨g,h⟩
      if a : args.length = rank s then
        (Active.assemble (rank s) fun i =>
          read rank n (args[i.val]'(a.symm ▸ i.isLt))).map (node s)
      else none
    else none
termination_by e => sizeOf e
decreasing_by
  apply Nat.lt_trans (List.sizeOf_lt_of_mem (List.getElem_mem _))
  simp; omega

theorem read_render (p : Term rank n) : read rank n (render p) = some p := by
  induction p with
  | hole x => simp [render,read,x.isLt]
  | node g args ih =>
    rw [render,read,dif_pos g.isLt]
    simp only [List.length_ofFn,dif_pos rfl]
    apply Option.map_eq_some'.mpr
    refine ⟨args,(Active.assembled ..).mpr ?_,rfl⟩
    intro i
    rw [List.getElem_ofFn]
    exact ih i

theorem render_read {p : Term rank n} {e : Expr} (ok : read rank n e = some p) :
    render p = e := by
  induction p generalizing e with
  | hole x =>
    cases e with
    | var y =>
      rw [read] at ok
      split at ok
      · cases ok; rfl
      · contradiction
    | app =>
      simp only [read] at ok
      split at ok <;> try contradiction
      split at ok <;> try contradiction
      obtain ⟨_,_,h⟩ := Option.map_eq_some'.mp ok
      contradiction
  | node g args ih =>
    cases e with
    | var y =>
      rw [read] at ok
      split at ok <;> cases ok
    | app s xs =>
      rw [read] at ok
      split at ok <;> try contradiction
      dsimp only at ok
      split at ok <;> try contradiction
      obtain ⟨ys,h,eq⟩ := Option.map_eq_some'.mp ok
      cases eq
      rw [render]
      congr 1
      apply List.ext_getElem
      · rw [List.length_ofFn]; symm; assumption
      · intro j l r
        rw [List.getElem_ofFn]
        rw [List.length_ofFn] at l
        exact ih ⟨j,l⟩ ((Active.assembled ..).mp h ⟨j,l⟩)

theorem read_iff (p : Term rank n) (e : Expr) :
    read rank n e = some p ↔ render p = e :=
  ⟨render_read,fun h => h ▸ read_render p⟩

def printRow (D : Constraint rank (Fin n)) : Row :=
  D.map fun e => (render e.lhs,render e.rhs)

def readRow (rank : Fin m → Nat) (n : Nat) : Row → Option (Constraint rank (Fin n))
  | [] => some []
  | (p,q) :: tail =>
    (read rank n p).bind fun a => (read rank n q).bind fun b =>
      (readRow rank n tail).map (⟨a,b⟩ :: ·)

theorem read_row (D : Constraint rank (Fin n)) (xs : Row) :
    readRow rank n xs = some D ↔ printRow D = xs := by
  induction xs generalizing D with
  | nil => cases D <;> simp [readRow,printRow]
  | cons pair xs ih =>
    obtain ⟨p,q⟩ := pair
    rw [readRow]
    simp only [Option.bind_eq_some,Option.map_eq_some',read_iff,ih]
    constructor
    · rintro ⟨a,rfl,b,rfl,tail,rfl,rfl⟩
      rfl
    · intro h
      cases D with
      | nil => contradiction
      | cons e tail =>
        obtain ⟨a,b⟩ := e
        obtain ⟨eq,rest⟩ := List.cons.inj h
        obtain ⟨l,r⟩ := Prod.mk.inj eq
        exact ⟨a,l,b,r,tail,rest,rfl⟩

def compact (E : Constraint rank (Fin n ⊕ Empty)) : Constraint rank (Fin n) :=
  E.map (Eqn.map fun x => hole (Sum.elim id Empty.elim x))

def reopen (E : Constraint rank (Fin n)) : Constraint rank (Fin n ⊕ Empty) :=
  E.map (Eqn.map fun x => hole (.inl x))

@[simp] theorem reopen_compact (E : Constraint rank (Fin n ⊕ Empty)) :
    reopen (compact E) = E := by
  have inv : (fun x : Fin n ⊕ Empty => hole (rank := rank)
      (Sum.inl (Sum.elim id Empty.elim x))) = (hole (H := Fin n ⊕ Empty)) := by
    funext x
    cases x with
    | inl => rfl
    | inr e => exact e.elim
  induction E with
  | nil => rfl
  | cons e tail ih =>
    cases e
    rw [reopen,compact,List.map_cons,List.map_cons]
    simp only [Eqn.map,sub_sub,sub,inv,sub_id]
    exact congrArg (_ :: ·) ih

end JCA.Decision.Syntax
