import JCA.Repeated.Reduction

/- A convenient signature for histories. Each rule is a pair of closed
   binary trees with colored leaves. Terms for the actual goals remain
   ordinary patterns. -/
namespace JCA.Repeated.History

inductive T (A : Type) where
  | atom (a : A)
  | pair (x y : T A)
  deriving DecidableEq

open T Binary

variable {A B H : Type}

abbrev Table (A : Type) := List (T A × T A)

inductive Goes (R : Table A) : T A → T A → Prop
  | same (x) : Goes R x x
  | step {x y} : (x,y) ∈ R → Goes R x y
  | chain {x y z} : Goes R x y → Goes R y z → Goes R x z
  | both {x y z w} : Goes R x y → Goes R z w → Goes R (pair x z) (pair y w)

def arity : Option A → Nat
  | none => 2
  | some _ => 0

abbrev Expr (A H : Type) := Pattern (arity (A := A)) H

def binary (x y : Expr A H) : Expr A H :=
  .node none fun i => if i.val = 0 then x else y

def literal : T A → Expr A H
  | .atom a => .node (some a) (fun i => nomatch i)
  | .pair x y => binary (literal x) (literal y)

def read (d : H → T A) : Expr A H → T A
  | .hole i => d i
  | .node (some a) _ => atom a
  | .node none xs => pair (read d (xs ⟨0,by change 0 < 2; decide⟩)) (read d (xs ⟨1,by change 1 < 2; decide⟩))

@[simp] theorem read_binary (d : H → T A) (x y : Expr A H) :
    read d (binary x y) = pair (read d x) (read d y) := rfl

@[simp] theorem read_literal (d : H → T A) (t : T A) :
    read d (literal t) = t := by
  induction t with
  | atom => rfl
  | pair _ _ ih jh => rw [literal,read_binary,ih,jh]

@[simp] theorem literal_read (t : Expr A Empty) : literal (read Empty.elim t) = t := by
  induction t with
  | hole x => exact nomatch x
  | node a args ih =>
    cases a with
    | some =>
      rw [read,literal]
      congr 1; funext i; exact nomatch i
    | none =>
      rw [read,literal,binary]
      congr 1; funext i
      have small : i.val < 2 := i.isLt
      by_cases h : i.val = 0
      · rw [if_pos h,ih,show i = ⟨0,by change 0 < 2; decide⟩ from Fin.ext h]
      · have one : i.val = 1 := by omega
        rw [if_neg h,ih,show i = ⟨1,by change 1 < 2; decide⟩ from Fin.ext one]

def alphabet (letters : Cover A) : Cover (Option A) where
  items := none :: letters.items.map some
  complete
    | none => .head _
    | some a => .tail _ (List.mem_map.mpr ⟨a,letters.complete a,rfl⟩)

variable [DecidableEq A] (letters : Cover A) (base : A) (R : Table A)

def catalog := tags (alphabet letters) arity R.length

def rules : Rules (catalog letters R) R.length :=
  table (alphabet letters) arity (fun i => literal (R.get i).1)
    (fun i => literal (R.get i).2) (literal (atom base))

theorem realize {x y : T A} (h : Goes R x y) :
    (rules letters base R).Reach (literal x) (literal y) := by
  induction h with
  | same => exact .refl _
  | step m =>
    obtain ⟨i,e⟩ := List.mem_iff_get.mp m
    have p := Rules.Reach.rule (R := rules letters base R) i
    change (rules letters base R).Reach (literal (R.get i).1) (literal (R.get i).2) at p
    rw [e] at p
    exact p
  | chain _ _ ih jh => exact .trans ih jh
  | both _ _ ih jh =>
    rw [literal,literal,binary,binary]
    apply Rules.Reach.node
    intro i
    split <;> assumption

theorem reflect {x y : Ground (catalog letters R)} (h : (rules letters base R).Reach x y) :
    Goes R (read Empty.elim x) (read Empty.elim y) := by
  induction h with
  | refl => exact .same _
  | rule i =>
    change Goes R (read Empty.elim (literal (R.get i).1)) (read Empty.elim (literal (R.get i).2))
    rw [read_literal,read_literal]
    exact .step (List.get_mem _ _)
  | trans _ _ ih jh => exact .chain ih jh
  | node g _ ih =>
    cases g with
    | some => exact .same _
    | none => exact .both (ih _) (ih _)

theorem read_fill (d : H → Ground (catalog letters R)) (s : Source (catalog letters R) H) :
    read Empty.elim (fill d s) = read (fun i => read Empty.elim (d i)) s := by
  induction s with
  | hole => rfl
  | node g _ ih => cases g <;> simp [fill,read,ih]

theorem possible (s t : Expr A H) :
    (rules letters base R).Possible s t ↔ ∃ d, Goes R (read d s) (read d t) := by
  constructor
  · rintro ⟨d,h⟩
    have p := reflect letters base R h
    rw [read_fill,read_fill] at p
    exact ⟨_,p⟩
  · rintro ⟨d,h⟩
    let e : H → Ground (catalog letters R) := fun i => literal (d i)
    have eq (v : Expr A H) : literal (read d v) = fill e v := by
      have a := literal_read (A := A) (fill e v)
      rw [read_fill] at a
      simpa [e] using a
    refine ⟨e,?_⟩
    rw [← eq,← eq]
    exact realize letters base R h

end JCA.Repeated.History
