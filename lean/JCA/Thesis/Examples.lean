import JCA.Thesis.Coverage

namespace JCA.Thesis.Examples

inductive Head where
  | unit | num | pair
  deriving DecidableEq

def F : Signature Unit Head where
  rank
    | .pair => 2
    | _ => 0
  arity
    | .num => 1
    | _ => 0
  sort _ _ := ()

def L : Language Unit where
  fn _ := Nat
  arity _ := 0
  pred _ := Empty
  degree p := p.elim

abbrev V := fun _ : Unit => Nat
abbrev Y := fun _ : Unit => Bool
abbrev Tree := Ty F V
abbrev T := TypeExpr F L Unit Y
abbrev E := Expr L Y ()
abbrev R := Row F V Unit Y
abbrev A := Formula F L Unit Y
abbrev W := Witness F L Unit Y

def M : Model L V where
  op n _ := n
  rel p := p.elim

def lit (n : Nat) : E := .app n (fun i => nomatch i)
def num (n : Nat) : Tree := .node .num (fun _ => n) (fun i => nomatch i)
def index (e : E) : T := .node .num (fun _ => e) (fun i => nomatch i)
def box (t : T) : T := .node .pair (fun i => nomatch i) (fun _ => t)
def boxed (n : Nat) : Tree := .node .pair (fun i => nomatch i) (fun _ => num n)

theorem many : Ty.Diverse F V := ⟨num 0,boxed 0,by intro e; cases e⟩

theorem num_inj {m n : Nat} (h : num m = num n) : m = n :=
  congrFun (eq_of_heq (Ty.node.inj h).2.1) (0 : Fin 1)

theorem boxed_inj {m n : Nat} (h : boxed m = boxed n) : m = n :=
  num_inj (congrFun (eq_of_heq (Ty.node.inj h).2.2) (0 : Fin 2))

def scope (late : Bool) : Scope Unit Y where
  q.types := ⟨fun _ => False,fun _ => if late then 1 else 0,fun {_ _} _ => Subsingleton.elim ..⟩
  q.side _ := ⟨fun h => h = true,fun h => if h then (if late then 0 else 1) else 2,by
    intro i j; cases i <;> cases j <;> cases late <;> simp⟩
  types := [()]
  side _ := [false,true]
  allTypes := by simp
  allSide := by intro s h; cases h <;> simp
  typeDec _ := .isFalse id
  sideDec _ h := inferInstanceAs (Decidable (h = true))

def pattern : T := box (index (.var false))

def nested : A :=
  [.types (.hole ()) pattern, .side () (.eq (.var false) (.var true))]

def tape (n : Nat) : R := ⟨fun _ => num 0,fun _ _ => n⟩

@[simp] theorem eval_index (r : R) (e : E) :
    (index e).eval (readSide M.read r.side) r.types = num (e.eval M (r.side ())) := by
  unfold index num
  rw [Term.eval]
  congr 1
  funext i; exact Fin.elim0 i

@[simp] theorem eval_box (r : R) (e : E) :
    (box (index e)).eval (readSide M.read r.side) r.types = boxed (e.eval M (r.side ())) := by
  unfold box boxed
  rw [Term.eval]
  congr 1
  · funext i; exact Fin.elim0 i
  · funext i; exact eval_index r e

theorem nested_row {r : R} (h : nested.Holds M r) :
    r.types () = boxed (r.side () true) := by
  have a := h _ (List.mem_cons_self ..)
  rw [Conjunct.Holds,pattern,eval_box] at a
  have b : r.side () false = r.side () true := h _ (List.mem_cons.mpr
    (.inr (List.mem_cons_self ..)))
  exact a.trans (congrArg boxed b)

theorem no_early_copy :
    ¬ (scope false).q.Wins (fun r : R => r.types () = boxed (r.side () true)) := by
  rintro ⟨f,l,ok⟩
  have same := l.typeCausal (tape 0) (tape 1) () (fun h => h)
    ⟨fun _ h _ => h.elim,fun _ _ _ lt => (Nat.not_lt_zero _ lt).elim⟩
  rw [ok,ok,l.sideInput _ _ _ rfl,l.sideInput _ _ _ rfl] at same
  exact Nat.zero_ne_one (boxed_inj same)

theorem late_copy : (scope true).q.Wins (nested.Holds M) := by
  let f (r : R) : R :=
    ⟨fun _ => boxed (r.side () true),fun _ _ => r.side () true⟩
  refine ⟨f,⟨fun _ _ h => h.elim,?_,?_,?_⟩,?_⟩
  · rintro r ⟨⟩ y h
    cases (show y = true from h)
    rfl
  · exact fun _ _ _ _ before => congrArg boxed (before.2 () true rfl (show 0 < 1 by decide))
  · rintro a b ⟨⟩ y h before
    cases y
    · exact before.2 () true rfl (by decide)
    · exact (h rfl).elim
  · intro r z mem
    simp [nested] at mem
    rcases mem with rfl | rfl
    · rw [Conjunct.Holds,pattern,eval_box]; rfl
    · rfl

/-- Moving the same output behind its input reverses acceptance. -/
theorem nested_order :
    ¬ Accepted M ((scope false).positive nested) ∧
      Accepted M ((scope true).positive nested) := by
  rw [(scope false).positive_iff M nested many (fun _ => 0),
      (scope true).positive_iff M nested many (fun _ => 0)]
  refine ⟨?_,late_copy⟩
  rintro ⟨f,l,h⟩
  exact no_early_copy ⟨f,l,fun a => nested_row (h a)⟩

/-- The compiler allocates two distinct names for the copies of v. -/
theorem repeated_leaf :
    letI := (scope false).typeDec
    (Frozen.list (scope false).q (fun _ => pattern) () [()]).map Frozen.name =
      [(0,[0,0]),(0,[1,0])] := by decide

def cyclic : Equations F (Expr L Y) Unit := [(.hole (),box (.hole ()))]

theorem occurs_rejected : cyclic.solve.isNone = true := by decide

def simultaneous : W where
  types _ := index (.var true)
  side _ b := if b then .var false else lit 0

/-- Replacements that mention one another see the original arguments. -/
theorem simultaneous_uses_old_values (h v : Nat) :
    let r : R := ⟨fun _ => num 0,fun _ y => if y then h else v⟩
    let t := simultaneous.act M r
    t.types () = num h ∧ t.side () true = v ∧ t.side () false = 0 := by
  intro r t
  exact ⟨eval_index r (.var true),rfl,rfl⟩

end JCA.Thesis.Examples

namespace JCA.Thesis.Examples

def guard (i : Nat) : A := [.types (.hole ()) (index (lit i))]
def goal (i : Nat) : A := [.side () (.eq (.var false) (lit i))]
def link : A := [.types (.hole ()) (index (.var false))]

theorem guard_iff (r : R) (i : Nat) : (guard i).Holds M r ↔ r.types () = num i := by
  simp only [guard,Formula.Holds,List.forall_mem_singleton,Conjunct.Holds,eval_index]
  rfl

theorem goal_iff (r : R) (i : Nat) : (goal i).Holds M r ↔ r.side () false = i := by
  simp only [goal,Formula.Holds,List.forall_mem_singleton]
  rfl

theorem link_iff (r : R) : link.Holds M r ↔ r.types () = num (r.side () false) := by
  simp only [link,Formula.Holds,List.forall_mem_singleton,Conjunct.Holds,eval_index]
  rfl

/-- The shared index link both activates the branch and proves its
    conclusion. The compiler sees this link by joint unification. -/
theorem bridge (i : Nat) :
    Accepted M ((scope false).strict (guard i ++ link) (goal i)) := by
  rw [(scope false).strict_iff M _ _ many]
  refine ⟨⟨⟨fun _ => num i,fun _ _ => i⟩,?_⟩,?_⟩
  · rw [Formula.append,guard_iff,link_iff]
    exact ⟨rfl,rfl⟩
  · intro r h
    rw [Formula.append,guard_iff,link_iff] at h
    exact (goal_iff r i).mpr (num_inj (h.2.symm.trans h.1))

/-- No independent type and side answers can handle both live branches.
    The type half can be any relation, including the trivial answer. -/
theorem independent_fails (types : (Unit → Tree) → Prop) (side : Family Y V → Prop) :
    let fits := fun i => Live (fun r : R =>
      (guard i).Holds M r ∧ types r.types ∧ side r.side) ((goal i).Holds M)
    ¬ (fits 0 ∧ fits 1) := by
  rintro fits ⟨⟨⟨a,ha,ta,sa⟩,zero⟩,⟨⟨b,hb,tb,_⟩,one⟩⟩
  have z := (goal_iff _ 0).mp (zero a ⟨ha,ta,sa⟩)
  have h := (goal_iff _ 1).mp (one ⟨b.types,a.side⟩
    ⟨(guard_iff _ 1).mpr ((guard_iff b 1).mp hb),tb,sa⟩)
  exact Nat.zero_ne_one (z.symm.trans h)

def escapePolicy : Policy F L Unit Y where
  validity := scope false
  closure := scope false
  sorts := [()]
  allSorts := by simp
  designated := Sum.elim (fun _ => true) (fun _ => false)
  fresh _ := false
  replace := Sum.elim (fun _ => true) (fun _ => false)
  mayRead _ _ := true
  universal := Sum.elim (fun _ => false) (fun p => p.2)
  le _ _ := false
  weak := true
  strong := false
  format _ := true

def escapeAtom : Conjunct F L Unit Y := .types (.hole ()) (box (index (.var true)))
def eraseEscape : W := ⟨fun _ => box (index (.var true)),fun _ => Expr.var⟩

/-- The simultaneous witness makes the equation an identity. Its raw
    spelling still fails the weak escape test. -/
theorem escape_before_substitution :
    escapePolicy.Legal eraseEscape ∧
    (∀ r, escapeAtom.Holds M (eraseEscape.act M r)) ∧
    ¬ escapePolicy.Answer M [] [escapeAtom] := by
  refine ⟨(escapePolicy.legalOK_iff eraseEscape).mp (by decide),?_,?_⟩
  · intro r
    rw [escapeAtom,Conjunct.Holds,eval_box]
    exact eval_box r (.var true)
  · rintro ⟨w,h⟩
    have weak := h.weak rfl escapeAtom (by simp)
    have fail : ¬ escapePolicy.Weak escapeAtom :=
      mt (escapePolicy.weakOK_iff escapeAtom).mpr (by decide)
    apply fail
    apply weak
    rintro ⟨f,l,ok⟩
    apply no_early_copy
    refine ⟨f,l,fun a => ?_⟩
    have eq := ok a
    rw [escapeAtom,Conjunct.Holds,eval_box] at eq
    exact eq

end JCA.Thesis.Examples
