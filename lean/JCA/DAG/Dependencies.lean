import JCA.DAG.Equality

namespace JCA.DAG
variable {S X I : Type} {rank : S → Nat}

def Child (next : I → List I) (i j : I) := i ∈ next j

variable [DecidableEq I]

/-- The first layer consists of vertices with no dependencies. Each
    later layer admits the parents whose children are all present. -/
def ready (next : I → List I) (old : List I) (i : I) : Bool :=
  (next i).all (fun j => decide (j ∈ old))

def acyclic (u : Space I) (next : I → List I) : Bool :=
  let done := u.close (ready next)
  u.list.all fun i => decide (i ∈ done)

theorem ready_iff (next : I → List I) (old : List I) (i : I) :
    ready next old i ↔ ∀ j, Child next j i → j ∈ old := by simp [Child,ready]

theorem acyclic_iff (u : Space I) (next : I → List I) :
    acyclic u next ↔ WellFounded (Child next) := by
  simp only [acyclic,List.all_eq_true,u.complete,true_implies,decide_eq_true_eq]
  constructor
  · intro h
    exact ⟨fun i => u.invariant (ready next) (Acc (Child next))
      (fun _ ih j test => Acc.intro j fun k edge => ih _ ((ready_iff ..).mp test k edge))
      i (h i)⟩
  · intro wf i
    exact wf.induction i fun _ ih => u.insert _ ((ready_iff ..).mpr ih)

namespace Graph
variable (G : Graph rank X I)

/-- Inspect children of every representative of the equality class,
    including the current vertex. -/
def dependencies (pairs : Edges I) (i : I) :=
  pairs.flatMap fun p => if i = p.1 then (G.read p.2).children else []

def compatible [DecidableEq S] (pairs : Edges I) : Bool :=
  pairs.all fun p => (G.read p.1).agree (G.read p.2)

variable [DecidableEq S] [DecidableEq X] (D : Edges I)

def Dep (j i : I) := ∃ k, G.Known D i k ∧ j ∈ (G.read k).children

def ClashFree := ∀ i j, G.Known D i j → Gate.agree (G.read i) (G.read j)

structure Proper : Prop where
  ok : G.ClashFree D
  wf : WellFounded (G.Dep D)

def legal (pairs : Edges I) : Bool :=
  G.compatible pairs && acyclic G.space (G.dependencies pairs)

theorem legal_iff : G.legal (G.table D) ↔ G.Proper D := by
  have same : Child (G.dependencies (G.table D)) = G.Dep D := by
    funext j i
    apply propext
    constructor
    · intro h
      obtain ⟨⟨a,b⟩,m,sub⟩ := List.mem_flatMap.mp h
      dsimp only at sub
      split at sub
      · rename_i eq
        subst a
        exact ⟨_,m,sub⟩
      · contradiction
    · rintro ⟨k,h,m⟩
      exact List.mem_flatMap.mpr ⟨(i,k),h,by simpa using m⟩
  rw [legal,Bool.and_eq_true,acyclic_iff,same]
  simp only [compatible,List.all_eq_true]
  exact ⟨fun h => ⟨fun i j m => h.1 (i,j) m,h.2⟩,
    fun h => ⟨fun ⟨i,j⟩ m => h.ok i j m,h.wf⟩⟩

variable {G D}

theorem Model.proper {η : X → Tree rank} {v : I → Tree rank} (m : G.Model D η v) :
    G.Proper D := by
  constructor
  · intro i j h
    apply Gate.agree_sound (η := η) (v := v)
    rw [← m.gates i,← m.gates j]
    exact m.forces h
  · apply Subrelation.wf _ (measure fun i => (v i).nodes).wf
    rintro j i ⟨k,h,child⟩
    change (v j).nodes < (v i).nodes
    rw [m.forces h]
    exact m.gates.decreases child

theorem Proper.label {i j : I} {f g : S} {a : Fin (rank f) → I} {b : Fin (rank g) → I}
    (p : G.Proper D) (h : G.Known D i j) (hi : G.read i = .node f a)
    (hj : G.read j = .node g b) : f = g := by
  have eq := p.ok i j h
  simpa [hi,hj,Gate.agree] using eq

end Graph
end JCA.DAG
