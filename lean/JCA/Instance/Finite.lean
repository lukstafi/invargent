import JCA.Instance.SourceSize

/- A finite source always admits an input bound. These lists need no
   equality test on ranked trees. The size proof also applies to smaller
   tables that share equal subtrees. -/
namespace JCA.Binary.Problem.Index

variable {G I H : Type} {L : Layout (G ⊕ I)} {R : Problem L H}

def subterms : Source L H → List (Source L H)
  | .hole x => [.hole x]
  | .node g xs => .node g xs :: (List.ofFn fun i => subterms (xs i)).flatten

theorem mem_subterms (t : Source L H) : t ∈ subterms t := by
  cases t <;> exact .head _

theorem subterms_closed (t : Source L H) : Downward (subterms t) := by
  induction t with
  | hole x => simp [Downward,subterms]
  | node g xs ih =>
    intro f ys mem j
    rw [subterms] at mem ⊢
    rcases List.mem_cons.mp mem with root | below
    · cases root
      exact .tail _ (List.mem_flatten.mpr
        ⟨_,List.mem_ofFn.mpr ⟨j,rfl⟩,mem_subterms _⟩)
    · obtain ⟨children,step,member⟩ := List.mem_flatten.mp below
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp step
      exact .tail _ (List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,ih i f ys member j⟩)

theorem forest_closed (ts : List (Source L H)) : Downward (ts.flatMap subterms) := by
  intro g args mem i
  obtain ⟨t,h,occ⟩ := List.mem_flatMap.mp mem
  exact List.mem_flatMap.mpr ⟨t,h,subterms_closed _ _ _ occ i⟩

private theorem sum_bounds {k : Nat} {ks : List Nat} (mem : k ∈ ks) : k ≤ ks.sum := by
  induction ks with
  | nil => contradiction
  | cons a rest ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp mem with rfl | tail
    · omega
    · have := ih tail; omega

def endpoints : R.Edge → List (Ground L)
  | ⟨_,.last⟩ => []
  | ⟨_,.hyp k _ b⟩ => [if b then R.right k else R.left k]

variable (E : R.Index)

def written := E.goals.items.flatMap fun i => [R.lhs i,R.rhs i]
def used := E.edges.items.flatMap endpoints

def treeSize :=
  (E.written.flatMap subterms).length + (E.used.flatMap subterms).length +
  (L.letters.map L.arity).sum + L.bound + E.data.items.length + E.goals.items.length

def finite : E.Input E.treeSize where
  terms := E.written.flatMap subterms
  ground := E.used.flatMap subterms
  lhs i := List.mem_flatMap.mpr ⟨_,List.mem_flatMap.mpr
    ⟨i,E.goals.complete i,.head _⟩,mem_subterms _⟩
  rhs i := List.mem_flatMap.mpr ⟨_,List.mem_flatMap.mpr
    ⟨i,E.goals.complete i,.tail _ (.head _)⟩,mem_subterms _⟩
  left i k h := List.mem_flatMap.mpr ⟨_,List.mem_flatMap.mpr
    ⟨⟨i,.hyp k h false⟩,E.edges.complete _,.head _⟩,mem_subterms _⟩
  right i k h := List.mem_flatMap.mpr ⟨_,List.mem_flatMap.mpr
    ⟨⟨i,.hyp k h true⟩,E.edges.complete _,.head _⟩,mem_subterms _⟩
  closed := forest_closed _
  closedGround := forest_closed _
  size := by unfold treeSize; omega
  width g := by
    have h : rank L g ≤ (L.letters.map L.arity).sum :=
      sum_bounds (List.mem_map.mpr ⟨.inl g,L.complete _,rfl⟩)
    unfold treeSize
    omega
  tags := by unfold treeSize; omega
  data := by unfold treeSize; omega
  goals := by unfold treeSize; omega

end JCA.Binary.Problem.Index
