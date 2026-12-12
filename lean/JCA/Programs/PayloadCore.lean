import JCA.Programs.Payload
import JCA.Programs.Core

namespace JCA.Programs.Payload
open InvarGenT

noncomputable section
variable {S : Type} {r : S → Nat} (P : Program r Bool) (symbols : Roster S) (a : P.Ty)

def indices (v : Triple P.rank) : P.Indices
  | false => v .h
  | true => v .k

def ctor (i : Bool) : Ctor where
  arity := 1
  Public := P.Indices
  Hidden := Unit
  result g := Core.encode P symbols (P.T g)
  datatype _ := ⟨_,_,_,rfl⟩
  guard g _ := g i = a
  field g _ _ := Core.encode P symbols (g (!i))

def pat (i : Bool) := Pat.ctor (ctor P symbols a i) (fun _ => .bind 0)
def expr := Expr.abs (n := 2) (fun j => pat P symbols a (Core.row j))
  (fun _ => 0) (fun _ => Fin.elim0) (fun _ => Fin.elim0)
  (fun _ => .var 0)

theorem binds (i : Bool) (g : P.Indices) (Δ : Bindings) :
    (pat P symbols a i).Binds (Core.encode P symbols (P.T g)) Δ ↔
      g i = a ∧ Δ = [(0,Core.encode P symbols (g (!i)))] := by
  rw [← Pat.up_iff,pat,Pat.up]
  constructor
  · rintro ⟨x,_,fields,result,guard,env,bindings⟩
    have same : x = g := P.T_inj.mp ((Core.injective P symbols).mp result)
    subst x
    have all : fields = (fun _ => [(0,Core.encode P symbols (g (!i)))]) := funext bindings
    exact ⟨guard,by rw [env,all]; rfl⟩
  · rintro ⟨guard,rfl⟩
    exact ⟨g,(),fun _ => [(0,Core.encode P symbols (g (!i)))],rfl,guard,rfl,fun _ => rfl⟩

variable (Γ : Env) (inv : Invariant)

theorem clause_iff (i : Bool) (g : P.Indices) (y : P.Ty) :
    Clause inv false false Γ (pat P symbols a i) Fin.elim0 Fin.elim0 (.var 0)
      (Core.encode P symbols (P.T g)) (Core.encode P symbols y) ↔
      (g i = a → y = g (!i)) := by
  constructor
  · rintro ⟨_,arm⟩ eq
    have h := (binds P symbols a i g _).mpr ⟨eq,rfl⟩
    obtain ⟨_,_,_,_,run⟩ := arm _ h (by simp [Facts])
    cases run (fun j => nomatch j) with
    | var member => exact (Core.injective P symbols).mp member
  · intro ok
    have fit := Pat.Fits.ctor (k := ctor P symbols a i) (args := fun _ => .bind 0)
      g (fun _ _ _ => .bind _ _)
    refine .arm (.inr fit) ?_
    intro Δ binding _
    obtain ⟨eq,rfl⟩ := (binds P symbols a i g Δ).mp binding
    exact .guards Fin.elim0 Fin.elim0 (fun i => nomatch i) (fun i => nomatch i)
      (fun _ => .var ((Core.injective P symbols).mpr (ok eq)))

def HasType (v : Triple P.rank) :=
  Typed inv false Γ (expr P symbols a)
    (Core.encode P symbols (P.arrow (P.T (indices P v)) (v .y)))

theorem typed_iff (v : Triple P.rank) : HasType P symbols a Γ inv v ↔ Safe a v := by
  rw [HasType,expr,Core.arrow]
  constructor
  · intro typed
    cases typed with
    | abs arms =>
      exact ⟨(clause_iff P symbols a Γ inv false _ _).mp (arms 0),
        (clause_iff P symbols a Γ inv true _ _).mp (arms 1)⟩
  · intro ok
    apply Judgment.abs
    intro j
    apply (clause_iff P symbols a Γ inv _ _ _).mpr
    cases Core.row j
    · exact ok.1
    · exact ok.2

theorem two_schemes :
    (∀ v, inst (left a) v → HasType P symbols a Γ inv v) ∧
    (∀ v, inst (right a) v → HasType P symbols a Γ inv v) :=
  ⟨fun v h => (typed_iff _ _ _ _ _ v).mpr (left_sound _ v h),
   fun v h => (typed_iff _ _ _ _ _ v).mpr (right_sound _ v h)⟩

theorem untypable_union {B : Type} (E : Constraint P.rank (Coord ⊕ B))
    (l : ∀ v, inst (left a) v → projects E v)
    (rgt : ∀ v, inst (right a) v → projects E v) :
    ¬ ∀ v, projects E v → HasType P symbols a Γ inv v := by
  intro h
  apply no_principal_equations P.alphabet a E _ l rgt
  exact fun v hv => (typed_iff _ _ _ _ _ _).mp (h v hv)

end
end JCA.Programs.Payload
