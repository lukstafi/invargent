import JCA.GroupRun.Power

namespace JCA.GroupRun
open Groups
open Words (Signature Letter step applyWord)

variable {S : Type} {rank : S → Nat} {n : Nat}
    (s : Signature rank) (b : Letter rank)

def tag (i : Fin n) (j : Fin (width i)) : Eqn rank (Fin (count n)) :=
  ⟨var (.h i j.succ),Pattern.lift (applyWord (label s b i j.succ.val) s.base)⟩

/-- One new unary node. Its child is the previous tag, already
    retained in the list of equations. -/
def push (i : Fin n) (j : Fin (width i)) (t : Body rank n × Page rank n) :=
  let u := step s.g t.1
  (u,(⟨var (.h i j.succ),u⟩ : Eqn rank _) :: t.2)

theorem push_list (i : Fin n) (tail : Page rank n) (k) (h : k ≤ width i) :
    Loop.iterate (push s i) (start s b i,tail) k h =
      (Pattern.lift (applyWord (label s b i k) s.base),
        (LowerRun.descend (width i) k h).map (tag s b i) ++ tail) := by
  induction k with
  | zero => rw [Loop.iterate,start_eq]; rfl
  | succ k ih =>
    rw [Loop.iterate,ih]
    simp only [LowerRun.descend,List.map_cons,List.cons_append,push,tag,Fin.val_succ,label,
      List.replicate_succ,List.cons_append]
    rfl

def tagCost (n : Nat) := Loop.budget n 2 + 12 + Loop.budget (stride n) 32 + 8

/-- The 32 ticks per new tag include the block arithmetic, one hole,
    the new unary node, the equation, a list cell and a state pair. -/
def writeTags (i : Fin n) (tail : Page rank n) :
    DAG.Run ((LowerRun.indices (width i)).map (tag s b i) ++ tail) (tagCost n) :=
  let init := startRun s b i
  let row := Loop.run (push s i) (init.result,tail) (d := 32)
    (fun j t => ⟨push s i j t,32,rfl,Nat.le_refl _⟩)
  ⟨row.result.2,init.ticks + row.ticks + 8,
    by rw [row.correct,init.correct,push_list]; rfl,
    Nat.add_le_add_right (Nat.add_le_add init.bound
      (Nat.le_trans row.bound (Loop.mono
        (Nat.le_of_succ_le (width_bound i)) (Nat.le_refl _)))) _⟩

theorem tags_eq (n : Nat) : lift (tags s b n) =
    (LowerRun.indices n).flatMap (fun i => (LowerRun.indices (width i)).map (tag s b i)) := by
  simp [lift,tags,tag,List.map_flatMap,number,Eqn.map,Pattern.sub,var,Function.comp_def]
  rfl

def tagsRun (n : Nat) (tail : Page rank n) :
    DAG.Run (lift (tags s b n) ++ tail) (Loop.budget n (tagCost n)) :=
  (Loop.flatOnto (fun i : Fin n => (LowerRun.indices (width i)).map (tag s b i))
    (writeTags s b) tail).change (by rw [tags_eq])

end JCA.GroupRun
