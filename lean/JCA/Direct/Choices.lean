import JCA.Direct.Reach
import JCA.Monadic.Leaves

namespace JCA.Direct
open Words Monadic

abbrev Tip (C : Type) (n : Nat) := Leaf C (Fin n)
abbrev Vertex (C : Type) (n : Nat) := Tip C n ⊕ Fin n

inductive Wire (C I : Type) (n : Nat)
  | always
  | tip (x : Fin n) (t : Tip C n)
  | path (row : I) (stage : Nat) (x y : Vertex C n)
deriving DecidableEq, Repr

variable {C I : Type} {n : Nat} [DecidableEq C] (ts : List (Tip C n))
    (U : Fin n → Prop) [DecidablePred U]
    (v : Wire C I n → Bool)

def Selects (tips : Fin n → Tip C n) :=
  v .always ∧ ∀ x t, v (.tip x t) ↔ tips x = t

def uniqueAt (x : Fin n) : CNF (Wire C I n) :=
  [ts.map (fun t => (.tip x t,true))] ++
    ts.flatMap fun t => ts.flatMap fun u =>
      if t = u then [] else [[(.tip x t,false),(.tip x u,false)]]

def choices : CNF (Wire C I n) :=
  force .always true ++ (names n).flatMap (uniqueAt ts)

def orderAt (x : Fin n) (t : Tip C n) : CNF (Wire C I n) :=
  if U x then match t with
    | .inl _ => force (.tip x t) false
    | .inr _ => (names n).flatMap fun y =>
      if y < x then [[(.tip x t,false),(.tip y t,false)]] else []
  else []

def order : CNF (Wire C I n) :=
  (names n).flatMap fun x => ts.flatMap (orderAt U x)

variable (all : ∀ t, t ∈ ts)
include all

theorem unique_iff (x) :
    Allowed v (uniqueAt ts x) ↔ ∃ a, ∀ t, v (.tip x t) ↔ a = t := by
  simp only [uniqueAt,allows_both,allows_cons,allows_empty,and_true,hit,
    allows_each,all,forall_const]
  constructor
  · rintro ⟨⟨l,mem,ha⟩,h⟩
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp mem
    change v (.tip x a) = true at ha
    refine ⟨a,fun t => ⟨fun ht => ?_,fun eq => eq ▸ ha⟩⟩
    by_cases eq : a = t
    · exact eq
    have no := h a t
    simp [eq,ha,ht] at no
  · rintro ⟨a,h⟩
    refine ⟨⟨_,List.mem_map.mpr ⟨a,all _,rfl⟩,(h a).mpr rfl⟩,fun t u => ?_⟩
    split
    · exact allows_empty _
    · rename_i ne
      by_cases on : v (.tip x t)
      · have off : ¬ v (.tip x u) :=
          fun yes => ne (((h t).mp on).symm.trans ((h u).mp yes))
        simp [off]
      · simp [on]

theorem choices_iff : Allowed v (choices ts) ↔ ∃ tips, Selects v tips := by
  simp only [choices,allows_both,allows_force,allows_each,named,forall_const,unique_iff ts v all]
  constructor
  · rintro ⟨yes,h⟩
    exact ⟨fun x => (h x).choose,yes,fun x => (h x).choose_spec⟩
  · rintro ⟨tips,yes,h⟩
    exact ⟨yes,fun x => ⟨tips x,h x⟩⟩

end JCA.Direct

namespace JCA.Direct
open Words Monadic
variable {S I : Type} {rank : S → Nat} {n : Nat}
    {ts : List (Tip (Const rank) n)} (all : ∀ t, t ∈ ts)
    {U : Fin n → Prop} [DecidablePred U]
    {v : Wire (Const rank) I n → Bool}
    {tips : Tips rank n} (sel : Selects v tips)
include all sel

theorem order_iff : Allowed v (order ts U) ↔ admissible U tips := by
  have off (x t) : v (.tip x t) = false ↔ tips x ≠ t := by
    rw [Ne,← sel.2]; simp
  simp only [order,allows_each,named,all,forall_const]
  unfold admissible
  constructor
  · intro ok
    apply List.all_eq_true.mpr
    intro x _
    split
    · rename_i u
      have h := ok x (tips x)
      simp only [orderAt,u,if_true] at h
      cases e : tips x with
      | inl z =>
        rw [e] at h
        exact ((off _ _).mp ((allows_force ..).mp h) e).elim
      | inr p =>
        rw [e] at h
        apply List.all_eq_true.mpr
        intro y _
        split
        · rename_i lt
          have l := (allows_each ..).mp h y (named y)
          simp only [lt,if_true,allows_cons,hit_cons,off,not_false_eq_true,
            hit_empty,or_false,allows_empty,and_true] at l
          have diff := l.resolve_left (fun ne => ne e)
          cases f : tips y with
          | inl => rfl
          | inr q =>
            have ne : p ≠ q := fun eq => diff (eq ▸ f)
            simp [ne]
        · rfl
    · rfl
  · intro ok x t
    have h := List.all_eq_true.mp ok x (named x)
    unfold orderAt
    split
    · rename_i u
      rw [if_pos u] at h
      cases t with
      | inl z =>
        rw [allows_force,off]
        intro eq
        rw [eq] at h
        contradiction
      | inr p =>
        simp only [allows_each,named,forall_const]
        intro y
        split
        · rename_i lt
          simp only [allows_cons,hit_cons,off,hit_empty,or_false,allows_empty,and_true]
          by_cases eq : tips x = .inr p
          · rw [eq] at h
            have l := List.all_eq_true.mp h y (named y)
            refine .inr fun same => ?_
            simp [lt,same] at l
          · exact .inl eq
        · exact allows_empty _
    · exact allows_empty _

end JCA.Direct
