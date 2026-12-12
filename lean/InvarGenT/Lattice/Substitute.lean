import InvarGenT.Lattice.Oracle

namespace InvarGenT.Lattice
variable {p : Order}

namespace Tree

def reads : Tree p → List Name
  | .name x => [x]
  | .join l r | .meet l r => l.reads ++ r.reads
  | _ => []

def InScope (scope : List Name) (t : Tree p) := ∀ y ∈ t.reads, y ∈ scope

def subst (x : Name) (t : Tree p) : Tree p → Tree p
  | .name y => if y = x then t else .name y
  | .meet l r => .meet (subst x t l) (subst x t r)
  | .join l r => .join (subst x t l) (subst x t r)
  | s => s

theorem eval_subst (a : Model p) (ρ : Name → a.d.V) (x : Name) (t s : Tree p) :
    (subst x t s).eval a ρ = s.eval a (fun y => if y = x then t.eval a ρ else ρ y) := by
  induction s with
  | name y => by_cases h : y = x <;> simp [subst,eval,h]
  | join | meet => simp_all [subst,eval]
  | _ => rfl

end Tree

namespace Point

def put (v : Point p) (x : Name) (b : Bool) : Point p :=
  ⟨v.w,fun y => if y = x then b else v.env y⟩

def Above (scope : List Name) (u v : Point p) :=
  (∀ i : Fin p.k, u.w.val.getMsbD i → v.w.val.getMsbD i) ∧
  ∀ y ∈ scope, u.env y → v.env y

theorem up {scope : List Name} {u v : Point p} (h : Above scope u v)
    {t : Tree p} (ok : t.InScope scope) (yes : u.val t) : v.val t := by
  induction t with
  | name y => exact h.2 y (ok _ (.head _)) yes
  | gen i => exact h.1 i yes
  | top => rfl
  | bot => contradiction
  | join l r ih jh =>
    simp only [Tree.InScope,Tree.reads,List.forall_mem_append] at ok
    exact (Bool.or_eq_true ..).mpr (((Bool.or_eq_true ..).mp yes).imp (ih ok.1) (jh ok.2))
  | meet l r ih jh =>
    simp only [Tree.InScope,Tree.reads,List.forall_mem_append] at ok
    exact (Bool.and_eq_true ..).mpr (((Bool.and_eq_true ..).mp yes).imp (ih ok.1) (jh ok.2))

end Point

namespace Search
variable (es gs : List (Edge p)) (x : Name)

def bind (x : Name) (t : Tree p) (e : Edge p) : Edge p :=
  ⟨Tree.subst x t e.left,Tree.subst x t e.right⟩

theorem bind_iff (a : Model p) (ρ : Name → a.d.V) (t : Tree p) (e : Edge p) :
    (bind x t e).holds a ρ ↔
      e.holds a (fun y => if y = x then t.eval a ρ else ρ y) := by
  simp [bind,Edge.holds,Tree.eval_subst]

/-- One term works uniformly over all models and inputs. -/
def Works (t : Tree p) :=
  ∀ a : Model p, a.Negative → ∀ ρ, Satisfies a ρ es →
    Satisfies a (fun y => if y = x then t.eval a ρ else ρ y) gs

def Local (t : Tree p) :=
  ∀ v : Point p, v.satisfies es → (v.put x (v.val t)).satisfies gs

theorem local_iff (h : Satisfiable es) (t : Tree p) : Local es gs x t ↔ Works es gs x t := by
  constructor
  · intro ok a n ρ pre e m
    apply (bind_iff x a ρ t e).mp
    exact (prop_iff h _).mpr (fun v hv =>
      (bind_iff x v.atBit v.env t e).mpr (ok v hv e m)) a n ρ pre
  · intro ok v hv e m
    apply (bind_iff x v.atBit v.env t e).mp
    exact (prop_iff h _).mp (fun a n ρ pre =>
      (bind_iff x a ρ t e).mpr (ok a n ρ pre e m)) v hv

def validate (t : Tree p) := gs.all fun e => valid es (bind x t e)

theorem validate_iff (t : Tree p) : validate es gs x t ↔ Works es gs x t := by
  simp only [validate,List.all_eq_true,valid_iff]
  constructor
  · intro h a n ρ pre e m
    exact (bind_iff x _ _ _ _).mp (h e m a n ρ pre)
  · intro h e m a n ρ pre
    exact (bind_iff x _ _ _ _).mpr (h a n ρ pre e m)

end Search
end InvarGenT.Lattice
