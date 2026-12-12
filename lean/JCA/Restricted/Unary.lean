import JCA.Restricted.Pack

namespace JCA.Restricted.Packed
open Programs Binary.Signature InvarGenT

noncomputable section
variable {X H : Type} (P : Program arity X)

def encode := Core.encode signature Core.binary
def T (t : Packed.Ty) := signature.T (fun _ => t)
def E (i : Bool) (t : Packed.Ty) := signature.E i (fun _ => t)

@[simp] theorem enc_inj {t u : Packed.Ty} : encode t = encode u ↔ t = u :=
  Core.injective _ _

@[simp] theorem T_inj {t u} : T t = T u ↔ t = u := by
  rw [T,T,Program.T_inj]; exact ⟨fun h => congrFun h (),by rintro rfl; rfl⟩

@[simp] theorem E_inj {i t u} : E i t = E i u ↔ t = u := by
  rw [E,E,Program.E_inj]; exact ⟨fun h => congrFun h (),by rintro rfl; rfl⟩

def K (i : Bool) : Ctor where
  arity := 1
  Public := Packed.Ty
  Hidden := P.β i → Packed.Ty
  result t := encode (T t)
  datatype _ := ⟨_,_,_,rfl⟩
  guard t b := t = (result P i).eval b
  field _ b _ := encode (E i ((field P i).eval b))

def U (i : Bool) : Ctor where
  arity := 1
  Public := Unit
  Hidden := P.γ i → Packed.Ty
  result _ := encode signature.R
  datatype _ := ⟨_,_,_,rfl⟩
  guard _ _ := True
  field _ c _ := encode (E i ((input P i).eval c))

def pat (i : Bool) := Pat.ctor (K P i) (fun _ => .bind 0)
def body (i : Bool) := Expr.ctor (U P i) (fun _ => .var 0)
def expr := Expr.abs (n := 2) (fun j => pat P (Core.row j))
  (fun _ => 0) (fun _ => Fin.elim0) (fun _ => Fin.elim0)
  (fun j => body P (Core.row j))

def values (i : Bool) (b : P.β i → Packed.Ty) : Bindings :=
  [(0,encode (E i (packG (P.beta i) b)))]

theorem binds (i : Bool) (s : Packed.Ty) (Δ : Bindings) :
    (pat P i).Binds (encode s) Δ ↔
      ∃ b, s = T (packG P.xs (before P i b)) ∧ Δ = values P i b := by
  rw [← Pat.up_iff,pat,Pat.up]
  constructor
  · rintro ⟨t,b,fields,e,guard,env,bindings⟩
    have same : T t = s := enc_inj.mp e
    have eq : t = packG P.xs (before P i b) := by
      exact Eq.trans (show t = (result P i).eval b from guard) (pack_eval _ _ _)
    have all : fields = (fun _ => values P i b) := by
      funext j
      have h : fields j = [(0,encode (E i ((field P i).eval b)))] := bindings j
      rw [field,pack_eval] at h
      exact h
    exact ⟨b,same.symm.trans (congrArg T eq),by rw [env,all]; rfl⟩
  · rintro ⟨b,rfl,rfl⟩
    refine ⟨_,b,fun _ => values P i b,rfl,(pack_eval _ _ _).symm,rfl,?_⟩
    intro j
    change _ = [(0,encode (E i ((field P i).eval b)))]
    rw [field,pack_eval]
    rfl

theorem apply_iff (i : Bool) (b : P.β i → Packed.Ty) (t : Packed.Ty) (Γ : Env)
    (inv : Invariant) :
    Typed inv false (Γ.extend (values P i b)) (body P i) (encode t) ↔
    t = signature.R ∧ ∃ c, after P i c = b := by
  rw [← gen_iff,body,gen]
  simp only [Formula.Holds,Formula.holds_each,gen,exists_eq_right]
  constructor
  · rintro ⟨_,c,out,_,arg⟩
    have eq : encode (E i ((input P i).eval c)) = encode (E i (packG (P.beta i) b)) :=
      arg ⟨0,Nat.zero_lt_succ _⟩
    rw [input,pack_eval,enc_inj,E_inj,pack_inj] at eq
    exact ⟨(enc_inj.mp out).symm,c,eq⟩
  · rintro ⟨rfl,c,h⟩
    refine ⟨(),c,rfl,trivial,?_⟩
    intro _
    change encode (E i ((input P i).eval c)) = encode (E i (packG (P.beta i) b))
    rw [input,pack_eval,enc_inj,E_inj,pack_inj]
    exact h

end
end JCA.Restricted.Packed
