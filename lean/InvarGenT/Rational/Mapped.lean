import InvarGenT.Rational.MoreTrees

namespace InvarGenT.Rational

variable {S : Signature} {A B C : Axis} {d b : Nat}
  {T : Roots S A B} {ps : Pairs A B}

def Signature.plain (S : Signature) := ∀ k, S.fields k = 0

namespace Tree
def map (f : A.V → B.V) : Tree S A → Tree S B
  | .node k v t => .node k (fun i => f (v i)) (fun i => map f (t i))

@[simp] theorem map_tag (f : A.V → B.V) (t : Tree S A) :
    (map (B := B) f t).tag = t.tag := by cases t; rfl

theorem map_field {f : A.V → B.V} (zero : f (A.cast 0) = B.cast 0)
    (t : Tree S A) (i : Nat) : (map (B := B) f t).field i = f (t.field i) := by
  cases t
  rw [map,field,field]
  split
  · rfl
  · exact zero.symm

theorem map_child (f : A.V → B.V) (t : Tree S A) (i : Nat) :
    (map (B := B) f t).child i = map f (t.child i) := by
  cases t
  rw [map,child,child]
  split
  · rfl
  · rw [map]

theorem map_walk (f : A.V → B.V) (t : Tree S A) (path : List Nat) :
    (map (B := B) f t).walk path = map f (t.walk path) := by
  induction path with
  | nil => rfl
  | cons _ _ ih => rw [walk,ih,map_child,walk]

theorem map_inj {f : A.V → B.V} (inj : ∀ {x y}, f x = f y → x = y)
    {x y : Tree S A} (eq : map (B := B) f x = map f y) : x = y := by
  induction x generalizing y with
  | node k v t ih =>
    cases y with
    | node l w u =>
      have tags := congrArg tag eq
      rw [map_tag,map_tag] at tags
      change k = l at tags; subst l
      simp only [map,node.injEq,heq_eq_eq,true_and] at eq
      have vals : v = w := funext fun i => inj (congrFun eq.1 i)
      have args : t = u := funext fun i => ih i (congrFun eq.2 i)
      rw [vals,args]

theorem map_plain (plain : S.plain) (f g : A.V → B.V) (x : Tree S A) :
    map (B := B) f x = map g x := by
  induction x with
  | node k v t ih =>
    rw [map,map]
    congr 1
    · funext i
      have := i.isLt
      have := plain k
      omega
    · exact funext ih

theorem plain_inverse (plain : S.plain) (f : A.V → B.V)
    (g : B.V → A.V) (x : Tree S A) : map (A := B) g (map f x) = x := by
  induction x with
  | node k v t ih =>
    rw [map,map]
    congr 1
    · funext i
      have := i.isLt
      have := plain k
      omega
    · exact funext ih

theorem plain_field (plain : S.plain) (x : Tree S A) (i : Nat) :
    x.field i = A.cast 0 := by
  cases x with
  | node k v t =>
    rw [field,dif_neg]
    rw [plain k]
    omega

end Tree

def Preserves (f : A.V → B.V) (T : Roots S A B) :=
  ∀ {x y}, (x,y) ∈ T → y = Tree.map f x

namespace Preserves
variable {f : A.V → B.V}
theorem deep (h : Preserves f T) (d : Nat) : Preserves f (visible d T) := by
  intro x y m
  obtain ⟨⟨t,u⟩,pair,hit⟩ := List.mem_flatMap.mp m
  obtain ⟨p,_,eq⟩ := List.mem_map.mp hit
  cases eq
  change u.walk p = Tree.map f (t.walk p)
  rw [h pair]
  exact Tree.map_walk _ _ _

theorem frame (h : Preserves f T)
    (inj : ∀ {x y : Tree S A}, Tree.map (B := B) f x = Tree.map f y → x = y)
    (parallel : Parallel b (ps ++ labels (visible d T))) : Frame d b T ps := by
  constructor
  · intro x y m
    rw [deep h d m,Tree.map_tag]
  · intro x y z w m n
    rw [deep h d m,deep h d n]
    exact ⟨congrArg _,inj⟩
  · exact parallel

end Preserves
end InvarGenT.Rational
