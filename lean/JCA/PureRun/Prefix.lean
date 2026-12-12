import JCA.PureRun.Written

namespace JCA.PureRun.Flat
open GroundPin renaming Alphabet → Kit
variable {S : Type} {rank : S → Nat}

/-- A tree is written as its constructor followed by each child's
    complete prefix word in argument order. -/
def preorder : Tree rank → List S
  | .node s args => s :: (List.ofFn fun i => preorder (args i)).flatten

def Unique (x : Tree rank) :=
  ∀ y : Tree rank, ∀ u v, preorder x ++ u = preorder y ++ v → x = y ∧ u = v

private theorem forest {n : Nat} (a b : Fin n → Tree rank) (tail : ∀ i, Unique (a i))
    (u v : List S)
    (eq : (List.ofFn fun i => preorder (a i)).flatten ++ u =
      (List.ofFn fun i => preorder (b i)).flatten ++ v) : a = b ∧ u = v := by
  induction n with
  | zero => exact ⟨funext fun i => (nomatch i),by simpa using eq⟩
  | succ n ih =>
    rw [List.ofFn_succ,List.flatten_cons,List.append_assoc,List.ofFn_succ (f := fun i =>
      preorder (b i)),List.flatten_cons,List.append_assoc] at eq
    obtain ⟨head,rest⟩ := tail 0 _ _ _ eq
    obtain ⟨children,done⟩ := ih (fun i => a i.succ) (fun i => b i.succ)
      (fun i => tail i.succ) rest
    refine ⟨funext fun i => ?_,done⟩
    exact Fin.cases head (fun j => congrFun children j) i

theorem unique (x : Tree rank) : Unique x := by
  induction x with
  | node s a ih =>
    rintro ⟨t,b⟩ u v eq
    rw [preorder,preorder,List.cons_append,List.cons_append,List.cons.injEq] at eq
    obtain ⟨rfl,e⟩ := eq
    obtain ⟨rfl,rfl⟩ := forest a b ih _ _ e
    exact ⟨rfl,rfl⟩

theorem injective {x y : Tree rank} (eq : preorder x = preorder y) : x = y :=
  (unique x y [] [] (by rw [eq])).1

private theorem leaves (a : S) (n : Nat) :
    (List.ofFn fun _ : Fin n => [a]).flatten = List.replicate n a := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.ofFn_succ,ih,List.replicate_succ]

private theorem part {n : Nat} (a : S) (w : List S) (p : Fin n) :
    (List.ofFn fun i => if i = p then w else [a]).flatten =
      List.replicate p.val a ++ (w ++ List.replicate (n-p.val-1) a) := by
  induction n with
  | zero => exact Fin.elim0 p
  | succ n ih =>
    cases p using Fin.cases with
    | zero => simp [List.ofFn_succ,leaves,Fin.succ_ne_zero]
    | succ i => simp [List.ofFn_succ,ih,List.replicate_succ,Ne.symm (Fin.succ_ne_zero i)]

variable (A : Kit rank)

def before := A.first.val
def after := rank A.g - A.first.val - 1

theorem count_sides : before A + after A + 1 = rank A.g := by
  have := A.first.isLt
  unfold before after
  omega

theorem base : preorder A.base = [A.a] := by
  rw [GroundPin.Alphabet.base,preorder]
  have nil (f : Fin (rank A.a) → List S) : List.ofFn f = [] :=
    List.eq_nil_of_length_eq_zero (by rw [List.length_ofFn,A.zero])
  rw [nil]; rfl

theorem step (i : Nat) : preorder (A.spine (i+1)) =
    A.g :: (List.replicate (before A) A.a ++
      (preorder (A.spine i) ++ List.replicate (after A) A.a)) := by
  change preorder (A.wrap (A.spine i)) = _
  rw [GroundPin.Alphabet.wrap,preorder]
  simp only [apply_ite preorder,base,part]
  rfl

theorem length (n : Nat) : (preorder (A.spine n)).length = 1+n*rank A.g := by
  induction n with
  | zero => change (preorder A.base).length = _; rw [base]; simp
  | succ n ih =>
    simp only [step,List.length_cons,List.length_append,List.length_replicate,ih,Nat.succ_mul]
    have := count_sides A
    omega

end JCA.PureRun.Flat
