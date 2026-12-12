import JCA.DAG.ReadCombinators

namespace JCA.DAG.Reader
variable {q : Nat} (rank : Fin q → Nat)

/-- The constants below depend only on the grammar. In particular they
    are independent of table lengths and arities supplied to the parser. -/
def edgeRate := prodRate 3 3

theorem edge_positive (m : Nat) : ((Codec.index m).prod (Codec.index m)).Positive := by
  intro e
  change 0 < ((Codec.index m).pack e.1 ++ (Codec.index m).pack e.2).length
  rw [List.length_append]
  exact Nat.lt_of_lt_of_le (positive_index m _) (Nat.le_add_right ..)

def readEdges (m : Nat) : Reader (equations m).read (listRate edgeRate) :=
  list (prod (index m) (index m)) (edge_positive m)

def cellRate := sumRate 3 (sigmaRate 3 (vecRate 3)) + 1

theorem cell_positive (n k : Nat) : (cell rank n k).Positive := by
  intro c
  cases c <;> exact Nat.succ_pos _

def readCell (n k : Nat) : Reader (cell rank n k).read cellRate :=
  via (sum (index n) (sigma (index q) (fun f => pointers k (rank f))))

def tableRate := vecRate cellRate

def readTable (n k : Nat) : Reader ((cell rank n k).vec k).read tableRate :=
  vec (readCell rank n k) (cell_positive rank n k) k

def planRate := sigmaRate tableRate (vecRate 3) + 1

def readPlan (n k : Nat) : Reader (plan rank n k).read planRate :=
  via (sigma (readTable rank n k) (fun _ => pointers k n))

def witnessRate := sigmaRate 3 planRate

def witness (n K : Nat) : Reader (candidate rank n K).read witnessRate :=
  sigma (index (K+1)) (fun k => readPlan rank n k.val)

def sourceRate :=
  let es := listRate edgeRate
  let data := prodRate (vecRate 1) (prodRate tableRate (prodRate es es))
  sigmaRate 1 (sigmaRate 1 data) + 1

def source : Reader (instanceCodec rank).read sourceRate :=
  via (sigma nat (fun n => sigma nat fun m =>
    prod (vec bool (by intro b; exact Nat.succ_pos _) n)
      (prod (readTable rank n m) (prod (readEdges m) (readEdges m)))))

end JCA.DAG.Reader
