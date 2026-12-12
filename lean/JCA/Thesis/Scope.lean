import JCA.Thesis.Compile

/- Definition 4.1. Keep the syntax of each conjunct so that scope checks
   can see even a variable removed by unification. -/
namespace JCA.Thesis

variable {S K X : Type} {F : Signature S K} {L : Language S} {Y : S → Type} {s : S}

abbrev Name (X : Type) (Y : S → Type) := X ⊕ ((s : S) × Y s)

def Expr.names : Expr L Y s → List (Y s)
  | .var y => [y]
  | .app _ args => (List.ofFn fun i => names (args i)).flatten

def Atom.names : Atom L Y s → List (Y s)
  | .eq u v => u.names ++ v.names
  | .rel _ args => (List.ofFn fun i => (args i).names).flatten

def Term.allNames : TypeExpr F L X Y → List (Name X Y)
  | .hole x => [.inl x]
  | .node k idx args =>
    ((List.ofFn fun j =>
      (idx j).names.map (fun y => Sum.inr ⟨F.sort k j,y⟩)).flatten) ++
    ((List.ofFn fun i => allNames (args i)).flatten)

def Conjunct.names : Conjunct F L X Y → List (Name X Y)
  | .types u v => u.allNames ++ v.allNames
  | .side s a => a.names.map (fun y => .inr ⟨s,y⟩)

def Conjunct.head : Conjunct F L X Y → Option (Name X Y)
  | .types (.hole x) _ => some (.inl x)
  | .side s (.eq (.var y) _) => some (.inr ⟨s,y⟩)
  | _ => none

abbrev Branches (F : Signature S K) (L : Language S) (X : Type) (Y : S → Type) :=
  List (Formula F L X Y × Formula F L X Y)

def Branches.names (B : Branches F L X Y) :=
  B.flatMap (fun b => (b.1 ++ b.2).flatMap Conjunct.names)

/-- The conventions for prior parameters determine which names are
    designated and which are replaced. The original universal moves used
    by the order test exclude names added by universal closure. -/
structure Policy (F : Signature S K) (L : Language S) (X : Type) (Y : S → Type) where
  validity : Scope X Y
  closure : Scope X Y
  sorts : List S
  allSorts : ∀ s, s ∈ sorts
  designated : Name X Y → Bool
  fresh : Name X Y → Bool
  replace : Name X Y → Bool
  mayRead : Name X Y → Name X Y → Bool
  universal : Name X Y → Bool
  le : Name X Y → Name X Y → Bool
  weak : Bool
  strong : Bool
  format : Formula F L X Y → Bool

namespace Policy

variable (P : Policy F L X Y) (a : Conjunct F L X Y)

def Weak :=
  (∃ k ∈ a.names, P.designated k) →
    ∀ u ∈ a.names, P.universal u → ∃ k ∈ a.names, P.designated k ∧ P.le u k

def Strong :=
  ∀ k, a.head = some k → P.designated k → ∀ u ∈ a.names, P.universal u → P.le u k

def weakOK :=
  !(a.names.any P.designated) ||
    a.names.all fun u => !(P.universal u) ||
      a.names.any fun k => P.designated k && P.le u k

def strongOK :=
  match a.head with
  | some k => !(P.designated k) || a.names.all fun u => !(P.universal u) || P.le u k
  | none => true

theorem weakOK_iff : P.weakOK a ↔ P.Weak a := by
  simp only [weakOK,Weak,Bool.or_eq_true,Bool.not_eq_true',Bool.and_eq_true,
    List.all_eq_true,Bool.eq_false_iff,List.any_eq_true]
  constructor
  · rintro (miss | ok) has u mem hu
    · exact (miss (List.any_eq_true.mpr has)).elim
    · exact (ok u mem).resolve_left (fun h => h hu)
  · intro h
    by_cases has : ∃ k ∈ a.names, P.designated k
    · right
      intro u mem
      by_cases hu : P.universal u
      · exact .inr (h has u mem hu)
      · exact .inl hu
    · exact .inl (fun eq => has (List.any_eq_true.mp eq))

theorem strongOK_iff : P.strongOK a ↔ P.Strong a := by
  unfold Strong strongOK
  cases a.head with
  | none => simp
  | some k =>
    simp only [Bool.or_eq_true,Bool.not_eq_true',List.all_eq_true,Bool.eq_false_iff,
      Option.some.injEq]
    constructor
    · rintro (miss | ok) _ rfl hk u mem hu
      · exact (miss hk).elim
      · exact (ok u mem).resolve_left (fun h => h hu)
    · intro h
      by_cases hk : P.designated k
      · right
        intro u mem
        by_cases hu : P.universal u
        · exact .inr (h k rfl hk u mem hu)
        · exact .inl hu
      · exact .inl hk

def names : List (Name X Y) :=
  P.validity.types.map .inl ++
    (P.sorts.flatMap fun s => (P.validity.side s).map fun y => .inr ⟨s,y⟩)

theorem names_cover (u : Name X Y) : u ∈ P.names := by
  rcases u with x | ⟨s,y⟩
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨x,P.validity.allTypes x,rfl⟩)
  · exact List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨s,P.allSorts s,List.mem_map.mpr ⟨y,P.validity.allSide s y,rfl⟩⟩)

variable (w : Witness F L X Y)

def Fixed : Name X Y → Prop
  | .inl x => w.types x = .hole x
  | .inr ⟨s,y⟩ => w.side s y = .var y

def reads : Name X Y → List (Name X Y)
  | .inl x => (w.types x).allNames
  | .inr ⟨s,y⟩ => (w.side s y).names.map (fun z => .inr ⟨s,z⟩)

def Legal :=
  ∀ u, (P.replace u = false → Fixed w u) ∧
    (P.replace u → ∀ v ∈ reads w u, P.mayRead u v)

def fixed : Name X Y → Bool
  | .inl x =>
    match w.types x with
    | .hole z => decide (P.validity.q.types.time z = P.validity.q.types.time x)
    | _ => false
  | .inr ⟨s,y⟩ =>
    match w.side s y with
    | .var z => decide ((P.validity.q.side s).time z = (P.validity.q.side s).time y)
    | _ => false

theorem fixed_iff (u : Name X Y) : P.fixed w u ↔ Fixed w u := by
  rcases u with x | ⟨s,y⟩
  · rw [fixed,Fixed]
    cases w.types x with
    | node => simp
    | hole z =>
      simp only [decide_eq_true_eq,Term.hole.injEq]
      exact ⟨P.validity.q.types.distinct,congrArg P.validity.q.types.time⟩
  · rw [fixed,Fixed]
    cases w.side s y with
    | app => simp
    | var z =>
      simp only [decide_eq_true_eq,Expr.var.injEq]
      exact ⟨(P.validity.q.side s).distinct,congrArg (P.validity.q.side s).time⟩

def legalOK :=
  P.names.all fun u =>
    if P.replace u then (reads w u).all (P.mayRead u) else P.fixed w u

theorem legalOK_iff : P.legalOK w ↔ P.Legal w := by
  rw [legalOK,List.all_eq_true]
  constructor
  · intro h u
    have ok := h u (P.names_cover u)
    cases hu : P.replace u <;> simp [hu,P.fixed_iff] at ok ⊢ <;> exact ok
  · intro h u _
    have ok := h u
    cases hu : P.replace u <;> simp [hu,P.fixed_iff] at ok ⊢ <;> exact ok

end Policy
end JCA.Thesis
