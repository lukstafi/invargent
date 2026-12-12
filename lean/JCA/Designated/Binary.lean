import JCA.Designated.Clauses
import JCA.Designated.Frontier

namespace JCA.Designated.Binary
open Pattern Certificate Clauses Frontier

def rank : Bool → Nat
  | false => 0
  | true => 2

def base : Tree rank := Tree.node false Fin.elim0

def alphabet : Alphabet rank := ⟨base,false,true,by decide⟩

abbrev Expr (n : Nat) := Term rank n

variable {m q n : Nat}

def a : Expr n := node false Fin.elim0
def pair (p q : Expr n) : Expr n := node true (fun i => if i.val = 0 then p else q)
def b : Expr n := pair a a

theorem pair_inj {p q s t : Expr n} (e : pair p q = pair s t) : p = s ∧ q = t := by
  have eq := eq_of_heq (Pattern.node.inj e).2
  exact ⟨congrFun eq ⟨0,by decide⟩,congrFun eq ⟨1,by decide⟩⟩

theorem different : (a : Expr n) ≠ b :=
  fun e => Bool.false_ne_true (Pattern.node.inj e).1

@[simp] theorem pair_occ (x : Fin n) (p q : Expr n) :
    occurs x (pair p q) ↔ occurs x p ∨ occurs x q := by
  constructor
  · rintro ⟨i,h⟩
    dsimp only at h
    split at h
    · exact .inl h
    · exact .inr h
  · exact fun h => h.elim (fun l => ⟨⟨0,by decide⟩,l⟩) (fun r => ⟨⟨1,by decide⟩,r⟩)

@[simp] theorem a_occ (x : Fin n) : ¬ occurs x a := by
  rintro ⟨i,_⟩
  exact Fin.elim0 i

@[simp] theorem b_occ (x : Fin n) : ¬ occurs x b := by simp [b]

@[simp] theorem a_sub (σ : Bodies rank n) : a.sub σ = a := by
  rw [a,sub]; congr 1; funext i; exact Fin.elim0 i

@[simp] theorem pair_sub (p q : Expr n) (σ : Bodies rank n) :
    (pair p q).sub σ = pair (p.sub σ) (q.sub σ) := by
  rw [pair,sub,pair]; congr 1; funext i; split <;> rfl

@[simp] theorem b_sub (σ : Bodies rank n) : b.sub σ = b := by simp [b]

def label : Nat → Expr n
  | 0 => a
  | j+1 => pair a (label j)

@[simp] theorem label_occ (x : Fin n) (j : Nat) : ¬ occurs x (label j) := by
  induction j <;> simp_all [label]

@[simp] theorem label_sub (σ : Bodies rank n) (j : Nat) :
    (label j).sub σ = label j := by induction j <;> simp_all [label]

theorem label_inj {i j : Nat} (h : (label i : Expr n) = label j) : i = j := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => rfl
    | succ => exact (Bool.false_ne_true (Pattern.node.inj h).1).elim
  | succ i ih =>
    cases j with
    | zero => exact (Bool.false_ne_true (Pattern.node.inj h.symm).1).elim
    | succ j => exact congrArg Nat.succ (ih (pair_inj h).2)

def seq (f : Fin q → Expr n) : List (Fin q) → Expr n
  | [] => a
  | j :: js => pair (f j) (seq f js)

@[simp] theorem seq_sub (f : Fin q → Expr n) (xs) (σ : Bodies rank n) :
    (seq f xs).sub σ = seq (fun j => (f j).sub σ) xs := by
  induction xs <;> simp_all [seq]

theorem seq_occ {f : Fin q → Expr n} {xs} {x} (o : occurs x (seq f xs)) :
    ∃ j, occurs x (f j) := by
  induction xs with
  | nil => exact (a_occ x o).elim
  | cons j js ih =>
    rw [seq,pair_occ] at o
    exact o.elim (fun h => ⟨j,h⟩) ih

def goal (r : Expr n) (j : Fin q) := pair r (pair (label j.val) (pair a b))

def payload (v : Fin m → Expr n) (l : Literal m) :=
  if l.2 then pair (v l.1) b else pair a (v l.1)

def cell (r : Expr n) (v : Fin m → Expr n) (j : Fin q) (l : Literal m) :=
  pair r (pair (label j.val) (payload v l))

@[simp] theorem goal_sub (r : Expr n) (j : Fin q) (σ : Bodies rank n) :
    (goal r j).sub σ = goal (r.sub σ) j := by simp [goal]

@[simp] theorem cell_sub (r : Expr n) (v : Fin m → Expr n) (j : Fin q) (l) (σ : Bodies rank n) :
    (cell r v j l).sub σ = cell (r.sub σ) (fun i => (v i).sub σ) j l := by
  cases h : l.2 <;> simp [cell,payload,h]

theorem made_pair {A : Expr n → Prop} {p q : Expr n} (h : Made A (pair p q)) :
    A (pair p q) ∨ Made A p ∧ Made A q := by
  cases h with
  | leaf yes => exact .inl yes
  | node children => exact .inr ⟨children ⟨0,by decide⟩,children ⟨1,by decide⟩⟩

end JCA.Designated.Binary
