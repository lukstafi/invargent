import JCA.Repeated.Grammar

namespace JCA.Repeated.History.Diagram
open T Binary Label

variable {A B U : Type} (D : Diagram A B U)
  {a : Cover A} {u : Cover U} {x y : Point A B U}

/-- Labels that can end up at the indicated checking state. -/
def localTo (r : Role) : Label A B U → Prop
  | mark s _ | state s _ => s = r
  | _ => False

/-- Every descendant of a checked tree uses only these labels. -/
def colors (r : Role) : Label A B U → Prop
  | mark s _ | state s _ => s = r
  | copy b _ => r = none ∨ r = some b
  | out _ => r ≠ none

def copyable : Label A B U → Prop
  | mark _ _ | copy _ _ => True
  | _ => False

def projectable : Label A B U → Prop
  | mark (some _) _ | out _ => True
  | _ => False

def test : Label A B U → U
  | mark _ v => D.leaf v
  | state _ q => q
  | _ => D.good

def erase (default : A) : Label A B U → A
  | mark _ v | copy _ v => v
  | _ => default

def display (start : T B) : Label A B U → T B
  | mark (some i) v => D.image i v
  | out z => atom z
  | _ => start

theorem display_out (start t : T B) : (t.map out).bind (D.display start) = t := by
  induction t <;> simp_all [display]

theorem checked (r : Role) (h : Goes (D.table a u) x (atom (state r D.good))) :
    x.All (localTo r) ∧ x.fold D.test D.node = D.good := by
  refine h.backward (localTo r) D.test D.node ?_ rfl
  intro s t m
  cases (D.rule_iff a u).mp m with
  | leaf => exact fun e => ⟨e,rfl⟩
  | branch => exact fun e => ⟨⟨e,e⟩,rfl⟩
  | side | center => exact False.elim
  | project i v =>
    have no (t : T B) : ¬ (t.map out).All (localTo (A := A) (U := U) r) := by
      induction t with
      | atom => exact id
      | pair _ _ ih _ => exact fun p => ih p.1
    exact fun p => (no _ p).elim

theorem descendants (r : Role) (h : Goes (D.table a u) x y) (start : x.All (colors r)) :
    y.All (colors r) := by
  refine h.forward (colors r) ?_ start
  intro s t m
  cases (D.rule_iff a u).mp m with
  | leaf => exact id
  | branch => exact fun e => e.1
  | side => exact fun e => .inr (Eq.symm e)
  | center => exact fun e => .inl (Eq.symm e)
  | project i v =>
    intro e
    change some i = r at e
    subst r
    exact T.all_map _ _ (fun _ => by simp [colors])

theorem current {r : Role} (typed : x.All (localTo r)) : x.All (colors r) :=
  T.mono typed fun l => by cases l <;> simp [localTo,colors]

theorem copy_meet (i : Bool) (side : x.All (colors (some i)))
    (center : x.All (colors none)) : x.All copyable := by
  apply T.mono (T.and side center)
  intro l
  cases l <;> simp [colors,copyable] <;> rintro rfl <;> simp

theorem output_meet (left : x.All (colors (some false)))
    (right : x.All (colors (some true))) : x.All projectable := by
  apply T.mono (T.and left right)
  intro l
  cases l <;> simp [colors,projectable] <;> rintro rfl <;> simp

theorem copied (default : A) (h : Goes (D.table a u) x y) (endAt : y.All copyable) :
    x.All copyable ∧ x.map (erase default) = y.map (erase default) := by
  refine h.backward copyable (fun v => atom (erase default v)) pair ?_ endAt
  intro s t m
  cases (D.rule_iff a u).mp m with
  | leaf | branch => exact False.elim
  | side | center => exact fun _ => ⟨trivial,rfl⟩
  | project i v =>
    have no (t : T B) : ¬ (t.map out).All (copyable (A := A) (U := U)) := by
      induction t with
      | atom => exact id
      | pair _ _ ih _ => exact fun p => ih p.1
    exact fun p => (no _ p).elim

theorem displayed (start : T B) (h : Goes (D.table a u) x y) (endAt : y.All projectable) :
    x.bind (D.display start) = y.bind (D.display start) := by
  refine (h.backward projectable (D.display start) pair ?_ endAt).2
  intro s t m
  cases (D.rule_iff a u).mp m with
  | leaf | branch | side | center => exact False.elim
  | project i v => exact fun _ => ⟨trivial,(D.display_out start _).symm⟩

theorem pure (default : A) {r : Role} (typed : x.All (localTo r)) (copy : x.All copyable) :
    x = (x.map (erase default)).map (mark r) := by
  induction x with
  | pair _ _ ih jh =>
    rw [map_pair,map_pair,← ih typed.1 copy.1,← jh typed.2 copy.2]
  | atom z =>
    cases z with
    | mark i v =>
      have eq : i = r := typed
      subst i; rfl
    | state => exact False.elim copy
    | _ => exact False.elim typed

end JCA.Repeated.History.Diagram
