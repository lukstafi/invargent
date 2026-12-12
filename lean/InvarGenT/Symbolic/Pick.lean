import InvarGenT.Symbolic.Attempt

namespace InvarGenT.Symbolic.SortModel
open Form
variable {M : SortModel}

structure Pick (M : SortModel) where
  x : Name
  t : Term M
  rest : Form M.language

def orient (xs : List Name) (t u : Term M) : Option (Pick M) :=
  match t with
  | .var x => if x ∈ xs ∧ x ∉ u.reads then some ⟨x,u,.top⟩ else none
  | _ => none

def fromAtom (xs : List Name) : Test M → Option (Pick M)
  | .eq t u => (orient xs t u).or (orient xs u t)
  | .le _ _ => none

def pick (xs : List Name) : Form M.language → Option (Pick M)
  | .atom a => fromAtom xs a
  | .and l r =>
    match pick xs l with
    | some b => some { b with rest := .and b.rest r }
    | none => (pick xs r).map fun b => { b with rest := .and l b.rest }
  | _ => none

def Pick.Good (xs : List Name) (p : Form M.language) (b : Pick M) :=
  b.x ∈ xs ∧ b.x ∉ b.t.reads ∧ ∀ w ρ, Holds w ρ p ↔
    Holds w ρ (.and (.atom (Test.eq (.var b.x) b.t)) b.rest)

theorem oriented {xs : List Name} {t u : Term M} {b : Pick M}
    (eq : orient xs t u = some b) :
    b.Good xs (.atom (Test.eq t u)) := by
  unfold orient at eq
  split at eq
  · split at eq
    · rename_i ok; cases eq
      exact ⟨ok.1,ok.2,fun _ _ => ⟨fun h => ⟨h,trivial⟩,fun h => h.1⟩⟩
    · contradiction
  · contradiction

theorem atom_good {xs : List Name} {a : Test M} {b : Pick M}
    (eq : fromAtom xs a = some b) : b.Good xs (.atom a) := by
  cases a with
  | le => contradiction
  | eq t u =>
    cases h : orient xs t u with
    | some c =>
      simp [fromAtom,h] at eq
      subst c; exact oriented h
    | none =>
      simp [fromAtom,h] at eq
      obtain ⟨m,no,ok⟩ := oriented eq
      exact ⟨m,no,fun w ρ => Iff.trans eq_comm (ok w ρ)⟩

theorem picked {xs : List Name} {p : Form M.language} {b : Pick M}
    (eq : pick xs p = some b) : b.Good xs p := by
  induction p generalizing b with
  | atom a => exact atom_good eq
  | and l r ih jh =>
    rw [pick] at eq
    split at eq
    · rename_i h; cases eq
      obtain ⟨m,no,ok⟩ := ih h
      exact ⟨m,no,fun w ρ => (and_congr_left fun _ => ok w ρ).trans and_assoc⟩
    · obtain ⟨c,h,rfl⟩ := Option.map_eq_some.mp eq
      obtain ⟨m,no,ok⟩ := jh h
      exact ⟨m,no,fun w ρ => (and_congr_right fun _ => ok w ρ).trans and_left_comm⟩
  | _ => contradiction

end InvarGenT.Symbolic.SortModel
