import InvarGenT.Multi.Circuit

namespace InvarGenT.Lattice.Multi

structure System (α : Type) where
  rules : List (Rule α)

variable {α : Type}

namespace System

def Models (S : System α) (a : Bits α) := ∀ r ∈ S.rules, r.holds a

def Covered (S : System α) (xs : List α) :=
  ∀ r ∈ S.rules, ∀ x ∈ r.rhs.support, x ∈ xs

def dual (S : System α) : System α := ⟨S.rules.map Rule.dual⟩

theorem dual_iff (S : System α) (a : Bits α) :
    S.dual.Models a ↔ S.Models a.flip := by
  simp [Models,dual,Rule.dual_iff]

def bad (S : System α) (a : Bits α) := S.rules.find? (Rule.violated a)

theorem settled (S : System α) (a : Bits α) : S.bad a = none ↔ S.Models a := by
  simp only [bad,List.find?_eq_none,Rule.not_violated,Models]

theorem failed {S : System α} {a : Bits α} {r : Rule α} (h : S.bad a = some r) :
    r ∈ S.rules ∧ r.violated a :=
  ⟨List.mem_of_find?_eq_some h,List.find?_some h⟩

end System

namespace Bits

def pending (a : Bits α) (xs : List α) := xs.countP (fun x => !a x)

variable [DecidableEq α]

def add (a : Bits α) (x : α) : Bits α := fun y => if y = x then true else a y

theorem before (a : Bits α) (x : α) : a.Below (a.add x) := by
  intro y yes
  simp [add,yes]

theorem after {a b : Bits α} (h : a.Below b) {x : α} (hit : b x) :
    (a.add x).Below b := by
  intro y yes
  by_cases same : y = x
  · exact same.symm ▸ hit
  · exact h y (by simpa [add,same] using yes)

theorem pending_le (a : Bits α) (x : α) (xs : List α) :
    (a.add x).pending xs ≤ a.pending xs := by
  unfold pending
  induction xs with
  | nil => exact Nat.le_refl _
  | cons y ys ih =>
    rw [List.countP_cons,List.countP_cons]
    by_cases same : y = x
    · exact Nat.add_le_add ih (by simp [add,same])
    · exact Nat.add_le_add ih (by simp [add,same])

theorem decrease {a : Bits α} {x : α} {xs : List α} (m : x ∈ xs) (off : a x = false) :
    (a.add x).pending xs < a.pending xs := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    simp only [pending,List.countP_cons]
    by_cases same : y = x
    · subst y
      have le := a.pending_le x ys
      simp only [pending] at le
      have on : a.add x x = true := by simp [add]
      simpa [on,off] using Nat.lt_succ_of_le le
    · have lt := ih ((List.mem_cons.mp m).resolve_left (Ne.symm same))
      exact Nat.add_lt_add_of_lt_of_le lt (by simp [add,same])

end Bits

namespace System
variable [DecidableEq α] (S : System α)

/-- Follow the first violated comparison. Each branch switches on a
    currently false bit. The fuel bounds depth and is never a timeout
    when initialized to the number of available bits. -/
def explore : Nat → Bits α → Option (Bits α)
  | 0, a => if (S.bad a).isNone then some a else none
  | n+1, a =>
    match S.bad a with
    | none => some a
    | some r => (r.rhs.repair a).findSome? fun x => explore n (a.add x)

def solve (xs : List α) := S.explore xs.length (fun _ => false)

variable {S} {a b : Bits α} {xs : List α} {n : Nat}

omit [DecidableEq α] in
theorem picked {β : Type} {l : List α} {g : α → Option β} {v : β}
    (ok : l.findSome? g = some v) : ∃ x ∈ l, g x = some v := by
  obtain ⟨_,x,_,rfl,m,_⟩ := List.findSome?_eq_some_iff.mp ok
  exact ⟨x,List.mem_append_right _ (.head _),m⟩

theorem explore_sound (ok : S.explore n a = some b) : S.Models b ∧ a.Below b := by
  induction n generalizing a with
  | zero =>
    cases eq : S.bad a <;> simp [explore,eq] at ok
    subst b
    exact ⟨(S.settled _).mp eq,Bits.Below.refl _⟩
  | succ n ih =>
    rw [explore] at ok
    cases eq : S.bad a with
    | none =>
      rw [eq] at ok
      cases ok
      exact ⟨(S.settled _).mp eq,Bits.Below.refl _⟩
    | some r =>
      rw [eq] at ok
      obtain ⟨x,_,win⟩ := picked ok
      exact ⟨(ih win).1,(a.before x).trans (ih win).2⟩

/-- An explanation of failure. A violated comparison demands a new bit,
    and each possible choice leads to a smaller refutation. If no choice
    is possible, this node is already a contradiction. -/
inductive Refuted (S : System α) : Bits α → Prop where
  | step {a : Bits α} {r : Rule α} : r ∈ S.rules → r.violated a →
      (∀ x ∈ r.rhs.repair a, Refuted S (a.add x)) → Refuted S a

theorem Refuted.no_model (h : S.Refuted a) (le : a.Below b) (model : S.Models b) : False := by
  induction h with
  | step m bad _ ih =>
    obtain ⟨x,hx,hit⟩ := Rule.progress le bad (model _ m)
    exact ih x hx (Bits.after le hit)

theorem refutation (cover : S.Covered xs) (fuel : a.pending xs ≤ n)
    (fail : S.explore n a = none) : S.Refuted a := by
  induction n generalizing a with
  | zero =>
    cases eq : S.bad a with
    | none => simp [explore,eq] at fail
    | some r =>
      obtain ⟨m,bad⟩ := failed eq
      refine .step m bad fun x h => ?_
      obtain ⟨mem,off⟩ := Circuit.repairing h
      have lt := Bits.decrease (cover _ m _ mem) off
      omega
  | succ n ih =>
    rw [explore] at fail
    cases eq : S.bad a with
    | none => rw [eq] at fail; contradiction
    | some r =>
      rw [eq] at fail
      obtain ⟨m,bad⟩ := failed eq
      refine .step m bad fun x h => ?_
      obtain ⟨mem,off⟩ := Circuit.repairing h
      have lt := Bits.decrease (cover _ m _ mem) off
      exact ih (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le lt fuel))
        (List.findSome?_eq_none_iff.mp fail x h)

theorem sound (ok : S.solve xs = some b) : S.Models b := (explore_sound ok).1

theorem complete (cover : S.Covered xs) : (S.solve xs).isSome ↔ ∃ a, S.Models a := by
  constructor
  · intro yes
    obtain ⟨b,h⟩ := Option.isSome_iff_exists.mp yes
    exact ⟨_,sound h⟩
  · rintro ⟨b,model⟩
    cases eq : S.solve xs with
    | some => rfl
    | none =>
      have no := refutation cover List.countP_le_length eq
      exact (no.no_model (fun _ h => by contradiction) model).elim

end System
end InvarGenT.Lattice.Multi
