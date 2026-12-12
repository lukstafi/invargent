import InvarGenT.Rational.Mixed

namespace InvarGenT.Rational

variable {S : Signature} {A B : Axis} {Γ : Type}

def graph {X Y : Type} (f : X → Y) (xs : List X) := xs.map fun x => (x,f x)

theorem graph_pair {X Y : Type} {f : X → Y} {xs : List X} {x : X} {y : Y}
    (m : (x,y) ∈ graph f xs) : y = f x := by
  obtain ⟨_,_,eq⟩ := List.mem_map.mp m
  cases eq; rfl

@[simp] theorem graph_left {X Y : Type} (f : X → Y) (xs : List X) :
    (graph f xs).map Prod.fst = xs := by simp [graph,Function.comp_def]

@[simp] theorem graph_right {X Y : Type} (f : X → Y) (xs : List X) :
    (graph f xs).map Prod.snd = xs.map f := by simp [graph,Function.comp_def]

namespace Play

theorem embedded (A : Axis) (d b : Nat) (ts : List (Tree S A.Q)) (vs : List A.Q.V) :
    Play d b (graph (Tree.map (A := A.Q) (B := A) A.embed) ts) (graph A.embed vs) := by
  let T := graph (Tree.map (A := A.Q) (B := A) A.embed) ts
  have map : Preserves A.embed T := fun m => graph_pair m
  refine ⟨Preserves.frame map (Tree.map_inj (fun h => A.embed_injective.mp h)) ?_,?_⟩
  · intro r s pairs t _ n
    have same : s = A.embed ∘ r := by
      funext i
      rcases pairs i with mem|⟨p,q⟩
      · rcases List.mem_append.mp mem with var|label
        · exact graph_pair (f := A.embed) var
        · obtain ⟨⟨x,y⟩,m,hit⟩ := List.mem_flatMap.mp label
          obtain ⟨j,_,eq⟩ := List.mem_map.mp hit
          have l : x.field j = r i := congrArg Prod.fst eq
          have u : y.field j = s i := congrArg Prod.snd eq
          change s i = A.embed (r i)
          rw [← l,← u,Preserves.deep map d m]
          exact Tree.map_field rfl _ _
      · rw [Function.comp_apply,p,q]; rfl
    rw [same,Formula.eval_embed]
    rfl
  · intro plain x y m
    exact (map m).trans (Tree.map_plain plain _ _ x)

/-- Pair any stack of free type and number variables. Building the
    earlier stack with a larger observation budget suffices. -/
theorem realize (A B : Axis) (d b : Nat) (ts : List (Tree S A)) (vs : List A.V) :
    ∃ T : Roots S A B, ∃ ps : Pairs A B,
      Play d b T ps ∧ T.map Prod.fst = ts ∧ ps.map Prod.fst = vs := by
  induction ts generalizing d b with
  | nil =>
    induction vs generalizing b with
    | nil => exact ⟨[],[],Play.empty _ _ _ _ _,rfl,rfl⟩
    | cons v vs ih =>
      obtain ⟨T,ps,p,ft,fp⟩ := ih (Linear.grow b)
      obtain ⟨w,next⟩ := p.add_number v
      exact ⟨T,(v,w) :: ps,next,ft,by rw [List.map_cons,fp]⟩
  | cons t ts ih =>
    obtain ⟨T,ps,p,ft,fp⟩ := ih (S.observe d) (S.prepare d b)
    obtain ⟨u,next⟩ := p.add_tree t
    exact ⟨(t,u) :: T,ps,next,by rw [List.map_cons,ft],fp⟩

end Play

namespace Mixed

/-- The rational submodel is elementary for these type and arithmetic
    tests. Existing parameters retain their original type trees. -/
theorem rational_iff (A : Axis) (p : Mixed S Γ) (σ : Γ)
    (ts : List (Tree S A.Q)) (vs : List A.Q.V) :
    p.holds A.Q ts vs σ ↔
      p.holds A (ts.map (Tree.map A.embed)) (vs.map A.embed) σ := by
  simpa using p.transfer σ (Play.embedded A _ _ ts vs)

def Sat (A : Axis) (p : Mixed S Γ) := ∃ σ ts vs, p.holds A ts vs σ

def Valid (A : Axis) (p : Mixed S Γ) := ∀ σ ts vs, p.holds A ts vs σ

theorem lift (A B : Axis) (p : Mixed S Γ) (σ : Γ)
    (ts : List (Tree S A)) (vs : List A.V) :
    ∃ us ws, (p.holds A ts vs σ ↔ p.holds B us ws σ) := by
  obtain ⟨T,ps,ok,rfl,rfl⟩ := Play.realize A B p.depth p.budget ts vs
  exact ⟨_,_,p.transfer σ ok⟩

theorem sat_iff (A B : Axis) (p : Mixed S Γ) : p.Sat A ↔ p.Sat B := by
  constructor
  · rintro ⟨σ,ts,vs,h⟩
    obtain ⟨us,ws,eq⟩ := lift A B p σ ts vs
    exact ⟨σ,us,ws,eq.mp h⟩
  · rintro ⟨σ,us,ws,h⟩
    obtain ⟨ts,vs,eq⟩ := lift B A p σ us ws
    exact ⟨σ,ts,vs,eq.mp h⟩

theorem valid_iff (A B : Axis) (p : Mixed S Γ) : p.Valid A ↔ p.Valid B := by
  constructor
  · intro valid σ us ws
    obtain ⟨ts,vs,eq⟩ := lift B A p σ us ws
    exact eq.mpr (valid σ ts vs)
  · intro valid σ ts vs
    obtain ⟨us,ws,eq⟩ := lift A B p σ ts vs
    exact eq.mpr (valid σ us ws)

end Mixed
end InvarGenT.Rational
