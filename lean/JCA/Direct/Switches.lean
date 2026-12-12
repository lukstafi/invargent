import JCA.Words.GuardSyntax

namespace JCA.Direct
open Words
variable {B V : Type} (v : B → Bool)

def hit (xs : List (B × Bool)) := ∃ l ∈ xs, v l.1 = l.2

@[simp] theorem hit_empty : ¬hit v [] := by simp [hit]
@[simp] theorem hit_cons (x : B) (b : Bool) (xs) :
    hit v ((x,b)::xs) ↔ v x = b ∨ hit v xs := by simp [hit]

@[simp] theorem allows_empty : Allowed v [] := by simp [Allowed]
@[simp] theorem allows_cons (c cs) :
    Allowed v (c::cs) ↔ hit v c ∧ Allowed v cs := List.forall_mem_cons

@[simp] theorem allows_both (a b : CNF B) :
    Allowed v (a ++ b) ↔ Allowed v a ∧ Allowed v b := List.forall_mem_append

@[simp] theorem allows_each (xs : List V) (f : V → CNF B) :
    Allowed v (xs.flatMap f) ↔ ∀ x ∈ xs, Allowed v (f x) := by
  simp only [Allowed,List.forall_mem_flatMap]

def force (x : B) (b : Bool) : CNF B := [[(x,b)]]

@[simp] theorem allows_force (x : B) (b : Bool) : Allowed v (force x b) ↔ v x = b := by
  simp [force]

/-- Inserting one enabled undirected edge into a reachability table.
    The new path either existed before or crosses the edge in one of
    the two directions. -/
def update (s new old a b c d : B) : CNF B :=
  [[(new,true),(old,false)],
   [(new,true),(s,false),(a,false),(b,false)],
   [(new,true),(s,false),(c,false),(d,false)],
   [(new,false),(old,true),(s,true)],
   [(new,false),(old,true),(a,true),(c,true)],
   [(new,false),(old,true),(a,true),(d,true)],
   [(new,false),(old,true),(b,true),(c,true)],
   [(new,false),(old,true),(b,true),(d,true)]]

theorem allows_update (s new old a b c d : B) :
    Allowed v (update s new old a b c d) ↔
      (v new ↔ v old ∨ v s ∧ ((v a ∧ v b) ∨ (v c ∧ v d))) := by
  simp only [update,allows_cons,hit_cons,hit_empty,allows_empty,or_false,and_true]
  generalize v new = n, v s = k, v old = o, v a = x, v b = y, v c = z, v d = t
  cases n <;> cases k <;> cases o <;> cases x <;> cases y <;> cases z <;> cases t <;> decide

end JCA.Direct
