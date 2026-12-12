import JCA.RationalSearch.Merge

namespace JCA.RationalSearch
open Merge
variable {S : Type} {rank : S → Nat} {n : Nat}

/-- A constructor record and its argument indices. -/
structure Row (rank : S → Nat) (n : Nat) where
  out : Fin n
  head : S
  args : Fin (rank head) → Fin n

structure Program (rank : S → Nat) (n : Nat) where
  rows : List (Row rank n)
  given : List (Edge n)
  asked : List (Edge n)

namespace Program
variable (P : Program rank n)

def Model (z : Fin n → Rational.Tree rank) :=
  (∀ r ∈ P.rows, z r.out = Rational.Tree.node r.head (fun j => z (r.args j))) ∧
  ∀ p ∈ P.given, z p.1 = z p.2

def Good := (∃ z, P.Model z) ∧ ∀ z, P.Model z → ∀ p ∈ P.asked, z p.1 = z p.2

variable [DecidableEq S]

def children (t : Table n) (a b : Row rank n) : List (Edge n) :=
  if t a.out = t b.out then
    if h : b.head = a.head then
      let args : Fin (rank a.head) → Fin n := h ▸ b.args
      (range (rank a.head)).items.map fun i => (a.args i,args i)
    else []
  else []

def demands (t : Table n) := P.given ++
  P.rows.flatMap fun a => P.rows.flatMap fun b => children t a b

def cls := solve P.demands

variable {P} {z : Fin n → Rational.Tree rank}

theorem Model.respects (h : P.Model z) : Respects z P.cls := by
  refine preserve P.demands ?_ _ (fun _ => rfl)
  intro t keep p m
  rcases List.mem_append.mp m with req | more
  · exact h.2 _ req
  obtain ⟨a,ma,rest⟩ := List.mem_flatMap.mp more
  obtain ⟨b,mb,pair⟩ := List.mem_flatMap.mp rest
  obtain ⟨i,f,a⟩ := a
  obtain ⟨j,g,b⟩ := b
  simp only [children] at pair
  split at pair
  · rename_i eq
    split at pair
    · rename_i top
      subst g
      obtain ⟨k,_,rfl⟩ := List.mem_map.mp pair
      have id : z i = z j := (keep i).symm.trans ((congrArg z eq).trans (keep j))
      have same := (h.1 _ ma).symm.trans (id.trans (h.1 _ mb))
      exact congrFun (eq_of_heq (Rational.Tree.node.inj same).2) k
    · contradiction
  · contradiction

variable (P)

def compatible := P.rows.all fun a => P.rows.all fun b =>
  decide (P.cls a.out = P.cls b.out → a.head = b.head)

theorem compatible_iff : P.compatible = true ↔
    ∀ a ∈ P.rows, ∀ b ∈ P.rows, P.cls a.out = P.cls b.out → a.head = b.head := by
  simp [compatible]
  constructor
  · intro h a ma b mb eq
    exact (h a ma b mb).resolve_left (not_not_intro eq)
  · intro h a ma b mb
    by_cases e : P.cls a.out = P.cls b.out
    · exact .inr (h a ma b mb e)
    · exact .inl e

theorem compatible_of_model {z : Fin n → Rational.Tree rank} (h : P.Model z) :
    P.compatible = true := by
  apply P.compatible_iff.mpr
  intro a ma b mb eq
  have same := (h.respects _).symm.trans ((congrArg z eq).trans (h.respects _))
  exact (Rational.Tree.node.inj ((h.1 _ ma).symm.trans (same.trans (h.1 _ mb)))).1

def mapped (r : Row rank n) : Layer rank n := ⟨r.head,P.cls ∘ r.args⟩

theorem agree (ok : P.compatible = true) {a b : Row rank n} (ma : a ∈ P.rows)
    (mb : b ∈ P.rows) (eq : P.cls a.out = P.cls b.out) : P.mapped a = P.mapped b := by
  have top := P.compatible_iff.mp ok a ma b mb eq
  obtain ⟨i,f,a⟩ := a
  obtain ⟨j,g,b⟩ := b
  change f = g at top
  subst g
  apply congrArg (Sigma.mk f)
  funext u
  apply solved P.demands (a u,b u)
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨_,ma,List.mem_flatMap.mpr ⟨_,mb,?_⟩⟩
  change solve P.demands i = solve P.demands j at eq
  simp [children,eq,(range _).complete]
  exact ⟨u,rfl,rfl⟩

def instruction (i : Fin n) := P.rows.find? (fun r => decide (P.cls r.out = i))

def form (i : Fin n) := (P.instruction i).map P.mapped

theorem at_row (ok : P.compatible = true) {r : Row rank n} (m : r ∈ P.rows) :
    P.form (P.cls r.out) = some (P.mapped r) := by
  rw [form]
  cases h : P.instruction _ with
  | none => exact (List.find?_eq_none.mp h _ m (decide_eq_true rfl)).elim
  | some s =>
    have eq := List.find?_some h
    exact congrArg some (P.agree ok (List.mem_of_find?_eq_some h) m (of_decide_eq_true eq))

end Program
end JCA.RationalSearch
