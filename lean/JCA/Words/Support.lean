import JCA.Words.Batch

namespace JCA.Words.Gate

variable {A X Y : Type}

/-- Rename just the ports used by a gate. -/
def rename (g : Gate A X) (f : ∀ x, x ∈ g.names → Y) : Gate A Y :=
  match g with
  | .unit x => .unit (f x (.head _))
  | .letter a x y => .letter a (f x (.head _)) (f y (.tail _ (.head _)))
  | .product x y z => .product (f x (.head _)) (f y (.tail _ (.head _)))
      (f z (.tail _ (.tail _ (.head _))))
  | .copy x y => .copy (f x (.head _)) (f y (.tail _ (.head _)))

theorem rename_iff (g : Gate A X) (f : ∀ x, x ∈ g.names → Y)
    {σ : X → List A} {τ : Y → List A} (agree : ∀ x h, τ (f x h) = σ x) :
    (g.rename f).Holds τ ↔ g.Holds σ := by
  cases g <;> simp [rename,Holds,agree]

variable (gs : List (Gate A X))

def support := gs.flatMap names

abbrev Port := {x : X // x ∈ support gs}

def pack (g : {g : Gate A X // g ∈ gs}) : Gate A (Port gs) :=
  g.val.rename fun x m => ⟨x,List.mem_flatMap.mpr ⟨_,g.property,m⟩⟩

/-- A repeated name has one value. Retaining its repeated checks keeps
    the compiler independent of a decision procedure for equality. -/
def batch : Batch A (Port gs) where
  xs := (support gs).attach
  cover _ := List.mem_attach ..
  gates := gs.attach.map (pack gs)

theorem batch_iff {σ : X → List A} {τ : Port gs → List A}
    (agree : ∀ x, τ x = σ x.val) : All τ (batch gs).gates ↔ All σ gs := by
  simp only [batch,All,List.forall_mem_map,List.mem_attach,forall_const]
  have equiv (g : {g : Gate A X // g ∈ gs}) : Holds τ (pack gs g) ↔ Holds σ g.val :=
    g.val.rename_iff _ (fun _ _ => agree _)
  simp only [equiv]
  exact ⟨fun h g mem => h ⟨g,mem⟩,fun h g => h g.val g.property⟩

def restrict (σ : X → List A) (x : Port gs) := σ x.val

noncomputable def extend (τ : Port gs → List A) (x : X) : List A := by
  classical
  exact if m : x ∈ support gs then τ ⟨x,m⟩ else []

@[simp] theorem restrict_extend (τ : Port gs → List A) : restrict gs (extend gs τ) = τ := by
  funext x
  simp [restrict,extend,x.property]

theorem feasible_iff : Feasible (batch gs).gates ↔ Feasible gs := by
  constructor
  · rintro ⟨τ,ok⟩
    refine ⟨extend gs τ,(batch_iff gs (τ := τ) ?_).mp ok⟩
    exact fun x => (congrFun (restrict_extend gs τ) x).symm
  · rintro ⟨σ,ok⟩
    exact ⟨restrict gs σ,(batch_iff gs (σ := σ) (fun _ => rfl)).mpr ok⟩

theorem support_bound : (support gs).length ≤ 3 * gs.length := by
  induction gs with
  | nil => simp [support]
  | cons g gs ih =>
    unfold support at *
    rw [List.flatMap_cons,List.length_append,List.length_cons]
    have small : g.names.length ≤ 3 := by cases g <;> simp [names]
    omega

end JCA.Words.Gate
