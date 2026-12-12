import InvarGenT.Rational.Play

namespace InvarGenT.Rational

inductive Place where
  | num (i : Nat)
  | field (t i : Nat)

variable {S : Signature} {A B : Axis} {Γ : Type}

/-- Arithmetic may inspect an explicit number variable or a numeric
    field of a selected type. Missing entries default to zero. -/
def Place.read (ts : List (Tree S A)) (vs : List A.V) : Place → A.V
  | .num i => vs[i]?.getD (A.cast 0)
  | .field t i => ((ts[t]?).map (Tree.field i)).getD (A.cast 0)

def Rel {X : Type} (ts : List X) (i j : Nat) (p : X → X → Prop) :=
  ∃ x y, ts[i]? = some x ∧ ts[j]? = some y ∧ p x y

/-- A first-order language for constructor equality with numeric fields.
    Constructors can be presented by a tag test, one child equation per
    type argument and one arithmetic equation per numeric field. -/
inductive Mixed (S : Signature) : Type → Type 1 where
  | tags {Γ : Type} (p : Γ → List S.Tag → Prop) : Mixed S Γ
  | arithmetic {Γ : Type} (slots : Nat → Place) (p : Formula Γ) : Mixed S Γ
  | same {Γ : Type} (i j : Nat) : Mixed S Γ
  | child {Γ : Type} (i k j : Nat) : Mixed S Γ
  | both {Γ : Type} (p q : Mixed S Γ) : Mixed S Γ
  | neg {Γ : Type} (p : Mixed S Γ) : Mixed S Γ
  | someNum {Γ : Type} (p : Mixed S Γ) : Mixed S Γ
  | someTree {Γ : Type} (p : Mixed S Γ) : Mixed S Γ
  | someShared {Γ I : Type} (p : Mixed S (Γ × I)) : Mixed S Γ

namespace Mixed

def holds (A : Axis) (ts : List (Tree S A)) (vs : List A.V) :
    {Γ : Type} → Mixed S Γ → Γ → Prop
  | _, .tags p, σ => p σ (ts.map Tree.tag)
  | _, .arithmetic slots p, σ => p.holds A (Place.read ts vs ∘ slots) σ
  | _, .same i j, _ => Rel ts i j Eq
  | _, .child i k j, _ => Rel ts i j fun x y => k < S.args x.tag ∧ x.child k = y
  | _, .both p q, σ => p.holds A ts vs σ ∧ q.holds A ts vs σ
  | _, .neg p, σ => ¬ p.holds A ts vs σ
  | _, .someNum p, σ => ∃ v, p.holds A ts (v :: vs) σ
  | _, .someTree p, σ => ∃ t, p.holds A (t :: ts) vs σ
  | _, .someShared p, σ => ∃ i, p.holds A ts vs (σ,i)

def depth : {Γ : Type} → Mixed S Γ → Nat
  | _, .child .. => 1
  | _, .both p q => max p.depth q.depth
  | _, .neg p | _, .someNum p | _, .someShared p => p.depth
  | _, .someTree p => S.observe p.depth
  | _, _ => 0

def bound : List Linear → Nat
  | [] => 0
  | t :: ts => max t.cost (bound ts)

theorem cost_le {ts : List Linear} {t : Linear} (m : t ∈ ts) : t.cost ≤ bound ts := by
  induction ts with
  | nil => contradiction
  | cons s ts ih =>
    rcases List.mem_cons.mp m with rfl|mem
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih mem) (Nat.le_max_right _ _)

def budget : {Γ : Type} → Mixed S Γ → Nat
  | _, .arithmetic _ p => bound p.observations
  | _, .both p q => max p.budget q.budget
  | _, .neg p | _, .someShared p => p.budget
  | _, .someNum p => Linear.grow p.budget
  | _, .someTree p => S.prepare p.depth p.budget
  | _, _ => 0

end Mixed

namespace Frame
variable {T : Roots S A B} {ps : Pairs A B} {d b : Nat}

theorem slots (T : Roots S A B) (ps : Pairs A B) (d : Nat) (p : Place) :
    Seen (ps ++ labels (visible d T))
      (p.read (T.map Prod.fst) (ps.map Prod.fst))
      (p.read (T.map Prod.snd) (ps.map Prod.snd)) := by
  cases p with
  | num i =>
    rw [Place.read,Place.read,List.getElem?_map,List.getElem?_map]
    cases eq : ps[i]? with
    | none => exact .inr ⟨rfl,rfl⟩
    | some pair => exact .inl (List.mem_append_left _ (List.mem_of_getElem? eq))
  | field t i =>
    rw [Place.read,Place.read,List.getElem?_map,List.getElem?_map]
    cases eq : T[t]? with
    | none => exact .inr ⟨rfl,rfl⟩
    | some pair =>
      by_cases hi : i < S.bound
      · exact .inl (List.mem_append_right _ (field_label
          (root_visible d (List.mem_of_getElem? eq)) hi))
      · have zero {M : Axis} (x : Tree S M) : x.field i = M.cast 0 := by
          cases x with
          | node k v ts =>
            rw [Tree.field,dif_neg]
            have := S.fields_le k
            omega
        exact .inr ⟨zero pair.1,zero pair.2⟩

theorem aligned (h : Frame d b T ps) :
    (T.map Prod.fst).map Tree.tag = (T.map Prod.snd).map Tree.tag := by
  simp only [List.map_map]
  apply List.map_congr_left
  intro p m
  exact h.tags (root_visible _ m)

theorem relation (T : Roots S A B) (i j : Nat)
    {p : Tree S A → Tree S A → Prop} {q : Tree S B → Tree S B → Prop}
    (ok : ∀ x ∈ T, ∀ y ∈ T, p x.1 y.1 ↔ q x.2 y.2) :
    Rel (T.map Prod.fst) i j p ↔ Rel (T.map Prod.snd) i j q := by
  simp only [Rel,List.getElem?_map]
  cases a : T[i]? <;> cases b : T[j]? <;> simp
  exact ok _ (List.mem_of_getElem? a) _ (List.mem_of_getElem? b)

end Frame
end InvarGenT.Rational

namespace InvarGenT.Rational
namespace Play
variable {S : Signature} {A B : Axis} {T : Roots S A B} {ps : Pairs A B} {d b : Nat}

theorem flip {X Y : Type} (xs : List (X × Y)) :
    (xs.map Prod.swap).map Prod.swap = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,ih]; rfl

theorem back_num (h : Play d (Linear.grow b) T ps) (y : B.V) :
    ∃ x : A.V, Play d b T ((x,y) :: ps) := by
  obtain ⟨x,matched⟩ := h.symm.add_number y
  have result := matched.symm
  rw [flip,List.map_cons,flip] at result
  exact ⟨x,result⟩

theorem back_tree (h : Play (S.observe d) (S.prepare d b) T ps) (y : Tree S B) :
    ∃ x : Tree S A, Play d b ((x,y) :: T) ps := by
  obtain ⟨x,matched⟩ := h.symm.add_tree y
  have result := matched.symm
  rw [List.map_cons,flip,flip] at result
  exact ⟨x,result⟩

end Play

namespace Mixed
variable {S : Signature} {A B : Axis} {Γ : Type}

/-- The numeric and type quantifiers can alternate in any order. Each
    binder adds the same kind of value on the two sides. -/
theorem transfer (p : Mixed S Γ) (σ : Γ) {T : Roots S A B} {ps : Pairs A B}
    (h : Play p.depth p.budget T ps) :
    p.holds A (T.map Prod.fst) (ps.map Prod.fst) σ ↔
    p.holds B (T.map Prod.snd) (ps.map Prod.snd) σ := by
  induction p generalizing T ps with
  | tags pred => rw [holds,holds,h.aligned]
  | arithmetic slots p =>
    apply Formula.transfer
    intro t m n
    exact h.tests _ _ (fun i => Frame.slots _ _ _ (slots i)) t (cost_le m) n
  | same i j =>
    exact Frame.relation _ _ _ (fun _ m _ n => h.lookup m n)
  | child i k j =>
    apply Frame.relation
    intro x m y n
    have tags := h.tags (root_visible 1 m)
    rw [← tags]
    apply and_congr_right
    intro bound
    exact h.same (child_visible (root_visible 0 m)
      (Nat.lt_of_lt_of_le bound (S.args_le _))) (root_visible 1 n)
  | both p q ih jh =>
    exact and_congr (ih σ (h.weaken (Nat.le_max_left _ _) (Nat.le_max_left _ _)))
      (jh σ (h.weaken (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
  | neg p ih => exact not_congr (ih σ h)
  | someShared p ih => exact exists_congr fun i => ih (σ,i) h
  | someNum p ih =>
    constructor
    · rintro ⟨x,hx⟩
      obtain ⟨y,match_⟩ := Play.add_number (b := p.budget) h x
      exact ⟨y,(ih σ match_).mp hx⟩
    · rintro ⟨y,hy⟩
      obtain ⟨x,match_⟩ := Play.back_num (b := p.budget) h y
      exact ⟨x,(ih σ match_).mpr hy⟩
  | someTree p ih =>
    constructor
    · rintro ⟨x,hx⟩
      obtain ⟨y,match_⟩ := Play.add_tree (d := p.depth) (b := p.budget) h x
      exact ⟨y,(ih σ match_).mp hx⟩
    · rintro ⟨y,hy⟩
      obtain ⟨x,match_⟩ := Play.back_tree (d := p.depth) (b := p.budget) h y
      exact ⟨x,(ih σ match_).mpr hy⟩

end Mixed
end InvarGenT.Rational
