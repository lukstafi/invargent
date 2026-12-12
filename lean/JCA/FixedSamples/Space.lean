import JCA.FixedSamples.Columns
import JCA.Constants.Count
import JCA.DAG.Saturation

namespace JCA.FixedSamples
open DAG Programs

variable {X S A B : Type} {n : Nat}

def product (xs : Space A) (ys : Space B) : Space (A × B) :=
  ⟨xs.list.flatMap (fun x => ys.list.map (x,·)),fun (x,y) =>
    List.mem_flatMap.mpr ⟨_,xs.complete x,List.mem_map.mpr ⟨_,ys.complete y,rfl⟩⟩⟩

@[simp] theorem product_size (xs : Space A) (ys : Space B) :
    (product xs ys).list.length = xs.list.length * ys.list.length := by
  rw [product,List.length_flatMap]
  exact Colouring.sum_of_map _ _ _ (fun _ => List.length_map _)

def tuples (xs : Space A) (n : Nat) : Space (Fin n → A) :=
  ⟨Decision.tuples n (fun _ => xs.list),fun f =>
    (Decision.mem_tuples _ _).mpr (fun i => xs.complete (f i))⟩

@[simp] theorem tuple_size (xs : Space A) (n : Nat) :
    (tuples xs n).list.length = xs.list.length ^ n := by
  rw [tuples,Constants.count_tuples]
  induction n with
  | zero => simp
  | succ n ih => rw [List.ofFn_succ,List.foldr_cons,ih,Nat.pow_succ,Nat.mul_comm]

def space (xs : Roster A) : Space A := ⟨xs.items,xs.complete⟩

def palette (ss : Roster S) (m : Nat) : Space (Column S m) :=
  product (space ss) (tuples (space ss) m)

@[simp] theorem palette_size (ss : Roster S) (m : Nat) :
    (palette ss m).list.length = ss.items.length ^ (m+1) := by
  rw [palette,product_size,tuple_size,Nat.pow_succ,Nat.mul_comm]
  rfl

def points (xs : Roster X) (ss : Roster S) : Roster (Point X S) where
  items := ((space xs).union (space ss)).list
  complete := ((space xs).union (space ss)).complete
  unique := by
    simp only [Space.union,space,List.Nodup,List.pairwise_append,List.pairwise_map]
    exact ⟨List.Pairwise.imp (fun ne eq => ne (Sum.inl.inj eq)) xs.unique,
      List.Pairwise.imp (fun ne eq => ne (Sum.inr.inj eq)) ss.unique,
      by simp⟩

@[simp] theorem point_size (xs : Roster X) (ss : Roster S) :
    (points xs ss).items.length = xs.items.length + ss.items.length := Space.union_length ..

def tupleEq [DecidableEq A] : DecidableEq (Fin n → A) := fun f g =>
  if h : (Space.fin n).list.all fun i => decide (f i = g i) then
    isTrue (funext fun i => of_decide_eq_true (List.all_eq_true.mp h i ((Space.fin n).complete i)))
  else
    isFalse (fun eq => h (List.all_eq_true.mpr fun i _ => decide_eq_true (congrFun eq i)))

end JCA.FixedSamples
