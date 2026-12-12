import JCA.Programs.Codec
import JCA.Programs.Translation

namespace JCA.Programs.Core
open InvarGenT

variable {S X : Type} {r : S → Nat} (P : Program r X) (symbols : Roster S)
noncomputable section

def K (i : Bool) : Ctor where
  arity := 1
  Public := P.Indices
  Hidden := P.β i → P.Ty
  result g := encode P symbols (P.T g)
  datatype _ := ⟨_,_,_,rfl⟩
  guard g b := g = P.introIndices i b
  field _ b _ := encode P symbols (P.E i b)

def U (i : Bool) : Ctor where
  arity := 1
  Public := Unit
  Hidden := P.γ i → P.Ty
  result _ := encode P symbols P.R
  datatype _ := ⟨_,_,_,rfl⟩
  guard _ _ := True
  field _ c _ := encode P symbols (P.E i (P.useIndices i c))

def pat (i : Bool) := Pat.ctor (K P symbols i) (fun _ => .bind 0)
def body (i : Bool) := Expr.ctor (U P symbols i) (fun _ => .var 0)
def row (j : Fin 2) := decide (j.val = 1)

def expr := Expr.abs (n := 2) (fun j => pat P symbols (row j))
  (fun _ => 0) (fun _ => Fin.elim0) (fun _ => Fin.elim0)
  (fun j => body P symbols (row j))

def values (i : Bool) (b : P.β i → P.Ty) : Bindings := [(0,encode P symbols (P.E i b))]

theorem fits (i : Bool) (g : P.Indices) :
    (pat P symbols i).Fits (encode P symbols (P.T g)) :=
  Pat.Fits.ctor (k := K P symbols i) g (fun _ _ _ => .bind _ _)

theorem binds (i : Bool) (g : P.Indices) (Δ : Bindings) :
    (pat P symbols i).Binds (encode P symbols (P.T g)) Δ ↔
      ∃ b, g = P.introIndices i b ∧ Δ = values P symbols i b := by
  rw [← Pat.up_iff,pat,Pat.up]
  constructor
  · rintro ⟨a,b,fields,result,guard,env,bindings⟩
    have same : a = g := P.T_inj.mp ((injective P symbols).mp result)
    have all : fields = (fun _ => values P symbols i b) := funext bindings
    refine ⟨b,same ▸ guard,?_⟩
    rw [env,all]
    rfl
  · rintro ⟨b,guard,rfl⟩
    exact ⟨g,b,fun _ => values P symbols i b,rfl,guard,rfl,fun _ => rfl⟩

theorem apply_iff (i : Bool) (b : P.β i → P.Ty) (t : P.Ty) (Γ : Env)
    (inv : Invariant) (chain : Bool) :
    Typed inv chain (Γ.extend (values P symbols i b))
      (body P symbols i) (encode P symbols t) ↔
    t = P.R ∧ ∃ c, P.useIndices i c = b := by
  rw [← gen_iff,body,gen]
  simp only [Formula.Holds,Formula.holds_each,gen,exists_eq_right]
  constructor
  · rintro ⟨_,c,out,_,arg⟩
    have field : encode P symbols (P.E i (P.useIndices i c)) = encode P symbols (P.E i b) :=
      arg ⟨0,Nat.zero_lt_succ _⟩
    exact ⟨((injective P symbols).mp out).symm,c,P.E_inj.mp ((injective P symbols).mp field)⟩
  · rintro ⟨rfl,c,h⟩
    refine ⟨(),c,rfl,trivial,?_⟩
    intro _
    change encode P symbols (P.E i (P.useIndices i c)) = encode P symbols (P.E i b)
    rw [h]

theorem clause_iff (i : Bool) (g : P.Indices) (t : P.Ty) (Γ : Env) (inv : Invariant) :
    Clause inv false false Γ (pat P symbols i) Fin.elim0 Fin.elim0 (body P symbols i)
      (encode P symbols (P.T g)) (encode P symbols t) ↔
      ∀ b, g = P.introIndices i b → t = P.R ∧ ∃ c, P.useIndices i c = b := by
  constructor
  · rintro ⟨_,arm⟩ b eq
    have h := (binds P symbols i g _).mpr ⟨b,eq,rfl⟩
    obtain ⟨_,_,_,_,run⟩ := arm _ h (by simp [Facts])
    exact (apply_iff P symbols i b t Γ inv false).mp (run (fun j => nomatch j))
  · intro ok
    refine .arm (.inr (fits P symbols i g)) ?_
    intro Δ binding _
    obtain ⟨b,eq,rfl⟩ := (binds P symbols i g Δ).mp binding
    exact .guards Fin.elim0 Fin.elim0 (fun i => nomatch i) (fun i => nomatch i)
      (fun _ => (apply_iff P symbols i b t Γ inv false).mpr (ok b eq))

end
end JCA.Programs.Core
