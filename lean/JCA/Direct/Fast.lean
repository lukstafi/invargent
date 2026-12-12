import JCA.Direct.Answer

namespace JCA.Direct.Fast
open Words Monadic

scoped instance {A B : Type} [Hashable A] [Hashable B] : Hashable (A ⊕ B) where
  hash
    | .inl x => mixHash 1 (hash x)
    | .inr y => mixHash 2 (hash y)

deriving instance Hashable for Direct.Wire, Unknown, Words.Guard, Words.GuardVar,
  Unary.CNF.Wire, Unary.Guarded.Node

variable {A X : Type} [DecidableEq X] [Hashable X]

def slot (k n : Nat) : Option (Fin n) :=
  if h : k < n then some ⟨k,h⟩ else none

omit [Hashable X] in
theorem slot_eq (xs : List X) (x : X) :
    slot (xs.idxOf x) xs.length = xs.finIdxOf? x := by
  induction xs with
  | nil => rfl
  | cons y xs ih =>
    rw [List.idxOf_cons,List.finIdxOf?_cons,← ih]
    have step (k n : Nat) : slot (k+1) (n+1) = (slot k n).map Fin.succ := by
      unfold slot
      split <;> split <;> first | rfl | omega
    cases y == x
    · exact step _ _
    · simp [slot]

/-- Use first-occurrence indices from the same dictionary as the SAT
    compiler. The fallback for a missing name is one past the last index. -/
def number (es : System A X) : System A (Fin (pool es).length) :=
  let xs := pool es
  let m := (Unary.CNF.fill 0 xs).1
  let n := xs.length
  let pos := fun x => slot (m.getD x n) n
  let encode (e : Expr A X) := e.filterMap fun
    | .inl a => some (.inl a)
    | .inr x => (pos x).map Sum.inr
  es.map fun e => (encode e.1,encode e.2)

theorem number_eq (es : System A X) : number es = Words.number es := by
  have lookup (xs : List X) (x : X) :
      slot ((Unary.CNF.fill 0 xs).1.getD x xs.length) xs.length = xs.finIdxOf? x := by
    rw [← slot_eq]
    have eq := Unary.CNF.table_get 0 xs x
    simp only [Nat.zero_add] at eq
    rw [eq]
  simp only [number,Words.number,Number.expr,lookup]
  rfl

end JCA.Direct.Fast

namespace JCA.Direct.Fast
open Words Monadic
variable {S I : Type} {rank : S → Nat} {n : Nat} [DecidableEq S] [DecidableEq I]
    [Hashable S] [Hashable I]
    (U : Fin n → Prop) [DecidablePred U] (mono : Mono rank)
    (alphabet : List S) (is : List I) (D C : I → Constraint rank (Fin n))

def many (a b : Letter rank) :=
  Fast.number (beforeNumbering U mono alphabet is D C a b)

theorem many_eq (a b : Letter rank) :
    many U mono alphabet is D C a b = Direct.many U mono alphabet is D C a b :=
  number_eq _

variable [Subsingleton (Letter rank)]
attribute [local instance] Unary.Guarded.letters

section
variable {A X B : Type} [Subsingleton A] [DecidableEq X] [DecidableEq B]
    [Hashable A] [Hashable X] [Hashable B]
    (cs : CNF B) (gs : List (Guard A X B)) (es : System A X)

@[nospecialize, noinline] def compile := Unary.CNF.fastNumbered (Unary.Links.build cs gs es)

theorem compile_eq : compile cs gs es = Unary.Links.compile cs gs es :=
  Unary.CNF.fast_eq _
end

def sat :=
  let ts := leaves rank alphabet n
  Fast.compile (clauses U mono ts is D C) (guards ts is) (plain U mono is D C)

theorem sat_eq : sat U mono alphabet is D C = Direct.sat U mono alphabet is D C :=
  Fast.compile_eq _ _ _

end JCA.Direct.Fast
