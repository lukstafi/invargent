import InvarGenT.Shared.License

namespace InvarGenT.Runtime.Shared

/-- A recursive function first takes the size, then a natural
    describing the depth. The call key is absent from the program. -/
structure Run where
  domain : Int → Int → Prop
  post : Int → Int → Int → Prop
  base : Int

namespace Run

def depth := Ty.data 0 [] []

def zero : Ctor where
  arity := 0
  Public := Unit
  Hidden := Unit
  result _ := depth
  datatype _ := ⟨_,_,_,rfl⟩
  field _ _ := Fin.elim0
  guard _ _ := True

def succ : Ctor := { zero with arity := 1, field := fun _ _ _ => depth }

def z : Expr := .ctor zero Fin.elim0
def next (e : Expr) : Expr := .ctor succ fun _ => e
def zp := Pat.ctor zero Fin.elim0
def sp := Pat.ctor succ (fun _ => .bind 2)

variable (d : Run)

def family : Family (Int × Int) Unit where
  tag := 1
  code p := [p.1,p.2]
  injective := by rintro ⟨_,_⟩ ⟨_,_⟩ eq; simpa using eq
  post p r _ := d.post p.1 p.2 r

def result (n k : Int) := d.family.ty (n,k)
def arrow (n k : Int) := Ty.arr (.int n) (.arr depth (d.result n k))
def scheme : Scheme := fun t => ∃ n k, d.domain n k ∧ t = d.arrow n k

def pack (r : Int) := Expr.ctor d.family.ctor (fun _ => .lit r)

/-- Variables 0, 1, 2, 3 stand for self, size, predecessor, and result. -/
def prior := Expr.app (.app (.var 0) (.var 1)) (.var 2)

def arity (i : Fin 2) := if i.val = 0 then 2 else 0

def left (_ : Fin 2) {m : Nat} (j : Fin m) : Expr := if j.val = 0 then .lit 1 else .var 3
def right (_ : Fin 2) {m : Nat} (j : Fin m) : Expr := if j.val = 0 then .var 3 else .var 1

def branch (i : Fin 2) : Expr := if i.val = 0 then .reject else d.pack (-5)

def inspect := Expr.abs (fun _ => .wild) arity (fun i => left i) (fun i => right i) d.branch

def consume := Expr.app d.inspect (.var 3)
def step := Expr.letIn (d.family.pat 3) prior d.consume

def inner := Expr.abs (n := 2) (fun i => if i.val = 0 then zp else sp)
  (fun _ => 0) (fun _ => Fin.elim0) (fun _ => Fin.elim0)
  (fun i => if i.val = 0 then d.pack d.base else d.step)

def rhs := Expr.abs (n := 1) (fun _ => .bind 1)
  (fun _ => 0) (fun _ => Fin.elim0) (fun _ => Fin.elim0) (fun _ => d.inner)

def invoke (n : Int) (a : Expr) := Expr.app (.app (.var 0) (.lit n)) a

def program (n : Int) (a : Expr) := Expr.letRec 0 d.scheme d.rhs (invoke n a)

end Run
end InvarGenT.Runtime.Shared

namespace InvarGenT.Runtime.Shared.Run

variable (d : Run) {inv : Invariant} {mode : Mode} {c : Bool} {Γ : Env} {n k r : Int}

/-- A package contains a single integer. The two coordinates of its
    type recover both the original size and the admitted instance. -/
theorem pack_ok (post : d.post n k r) :
    Judgment inv mode c Γ (d.pack r) (d.result n k) :=
  .ctor (k := d.family.ctor) (n,k) (r,()) post fun _ => .lit r

theorem zp_iff {Δ} : zp.Binds depth Δ ↔ Δ = [] := by
  constructor
  · intro h
    cases h with
    | ctor _ _ fields _ _ => simp [gather,zero]
  · rintro rfl
    exact .ctor (k := zero) () () Fin.elim0 trivial (fun j => Fin.elim0 j)

theorem sp_iff {Δ} : sp.Binds depth Δ ↔ Δ = [(2,depth)] := by
  constructor
  · intro h
    cases h with
    | ctor _ _ fields _ bind =>
      have single (i) : fields i = [(2,depth)] := by
        have b := bind i
        generalize fields i = v at b ⊢
        cases b
        rfl
      simp [gather,single,succ]
  · rintro rfl
    exact .ctor (k := succ) () () (fun _ => [(2,depth)]) trivial (fun _ => .bind ..)

def scopedEnv (Γ : Env) (n : Int) :=
  ((Γ.push 0 d.scheme).extend [(1,.int n)]).extend [(2,depth)]

theorem prior_ok (ok : d.domain n k) :
    Judgment inv mode c (d.scopedEnv Γ n) prior (d.result n k) :=
  .app (.app (.var ⟨n,k,ok,rfl⟩) (.var rfl)) (.var rfl)

end InvarGenT.Runtime.Shared.Run
