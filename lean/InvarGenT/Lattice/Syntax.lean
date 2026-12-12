import InvarGenT.Lattice.Projection
import InvarGenT.Lattice.Evaluate

namespace InvarGenT.Lattice
open Symbolic SortModel
variable {p : Order}

inductive Tree (p : Order) where
  | name (x : Name)
  | gen (i : Fin p.k)
  | top
  | bot
  | meet (t u : Tree p)
  | join (t u : Tree p)
deriving DecidableEq

namespace Tree
variable (a : Model p) (ρ : Name → a.d.V)

def eval : Tree p → a.d.V
  | .name x => ρ x
  | .gen i => a.g i
  | .top => a.d.top
  | .bot => a.d.bot
  | .meet t u => a.d.meet (t.eval) (u.eval)
  | .join t u => a.d.join (t.eval) (u.eval)

/-- Values at the children of joins are the only ones that need to
    be decided by the separating cut. -/
def sites (t : Tree p) : List a.d.V :=
  match t with
  | .join l r => l.eval a ρ :: r.eval a ρ :: (sites l ++ sites r)
  | .meet l r => sites l ++ sites r
  | _ => []

def compile : Tree p → p.Expr
  | .name x => .var x
  | .gen i => .const i
  | .top => .lit (BitVec.allOnes _)
  | .bot => .lit (0 : BitVec (p.k+1))
  | .meet l r => .app Order.Op.meet l.compile r.compile
  | .join l r => .app Order.Op.join l.compile r.compile

theorem compile_eq (t : Tree p) (w : p.World) (σ : Values p.model.language) :
    t.compile.eval w σ = t.eval (p.powerset w) σ := by
  induction t with
  | join l r ih jh | meet l r ih jh =>
    rw [compile,Term.eval,ih,jh]; rfl
  | _ => rfl

theorem commute {xs : List a.d.V} (s : a.Projection xs) (t : Tree p)
    (cover : ∀ x ∈ t.sites a ρ, x ∈ xs) :
    t.compile.eval (a.world s.extra) (fun x => s.proj (ρ x)) = s.proj (t.eval a ρ) := by
  induction t with
  | name => rfl
  | gen i => exact (s.declared i).symm
  | top => exact s.top.symm
  | bot => exact s.bot.symm
  | meet l r ih jh =>
    simp only [sites,List.forall_mem_append] at cover
    rw [compile,Term.eval,ih cover.1,jh cover.2,eval,s.meet]; rfl
  | join l r ih jh =>
    simp only [sites,List.forall_mem_cons,List.forall_mem_append] at cover
    rw [compile,Term.eval,ih cover.2.2.1,jh cover.2.2.2,eval,s.join cover.1 cover.2.1]; rfl

end Tree

/-- Equality contributes a comparison in each direction. -/
structure Edge (p : Order) where
  left : Tree p
  right : Tree p

namespace Edge
variable (a : Model p) (ρ : Name → a.d.V)

def holds (e : Edge p) := a.d.le (e.left.eval a ρ) (e.right.eval a ρ)
def sites (e : Edge p) := e.left.sites a ρ ++ e.right.sites a ρ
def compile (e : Edge p) : p.Atom := .le e.left.compile e.right.compile

theorem compile_iff (e : Edge p) (w : p.World) (σ : Values p.model.language) :
    Test.holds w σ e.compile ↔ e.holds (p.powerset w) σ := by
  rw [compile,Test.holds,Tree.compile_eq,Tree.compile_eq]; rfl

theorem commute {xs : List a.d.V} (s : a.Projection xs) (e : Edge p)
    (cover : ∀ x ∈ e.sites a ρ, x ∈ xs) :
    Test.holds (a.world s.extra) (fun x => s.proj (ρ x)) e.compile ↔
      subset (s.proj (e.left.eval a ρ)) (s.proj (e.right.eval a ρ)) := by
  simp only [sites,List.forall_mem_append] at cover
  rw [compile,Test.holds,e.left.commute a ρ s cover.1,e.right.commute a ρ s cover.2]
  rfl

end Edge

def Satisfies (a : Model p) (ρ : Name → a.d.V) (es : List (Edge p)) :=
  ∀ e ∈ es, e.holds a ρ

theorem equations (a : Model p) (ρ : Name → a.d.V) (t u : Tree p) :
    Satisfies a ρ [⟨t,u⟩,⟨u,t⟩] ↔ t.eval a ρ = u.eval a ρ := by
  simp [Satisfies,Edge.holds]
  exact ⟨fun h => a.d.antisymm h.1 h.2,fun h => by rw [h]; exact ⟨a.d.refl _,a.d.refl _⟩⟩

end InvarGenT.Lattice
