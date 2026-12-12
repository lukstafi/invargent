import InvarGenT.Native.Word
import InvarGenT.Loading

namespace InvarGenT.Native

private def thunk (e : Expr) : Expr :=
  .abs (n := 1) (fun _ => .wild) (fun _ => 0) (fun _ => Fin.elim0)
    (fun _ => Fin.elim0) (fun _ => e)

/-- The checker must type the dormant assertion. Nesting it in a
    function keeps the ordinary value restriction intact. -/
def carry (e proof : Expr) := Expr.app (thunk e) (thunk proof)

private theorem thunk_iff {inv : Invariant} {Γ : Env} {e : Expr} {u t : Ty} :
    Typed inv false Γ (thunk e) (.arr u t) ↔ Typed inv false Γ e t := by
  have eq : Γ.extend [] = Γ := by funext x a; rfl
  constructor
  · intro h
    cases h with
    | abs arms =>
      cases arms 0 with
      | arm _ body =>
        cases body [] (.wild u) (by intro h; cases h) with
        | guards _ _ _ _ go => rw [← eq]; exact go (fun j => Fin.elim0 j)
  · intro h
    refine .abs fun _ => .arm (.inr (.wild _)) ?_
    intro Δ b _
    cases b
    rw [eq]
    exact .guards Fin.elim0 Fin.elim0 (fun j => Fin.elim0 j) (fun j => Fin.elim0 j) (fun _ => h)

theorem carry_iff {inv : Invariant} {Γ : Env} {e p : Expr} {c : Bool} {t : Ty} :
    Typed inv c Γ (carry e p) t ↔ Typed inv false Γ e t ∧ ∃ u, Typed inv false Γ p u := by
  constructor
  · intro h
    cases h with
    | app ret proof =>
      refine ⟨thunk_iff.mp ret, ?_⟩
      cases proof with
      | abs arms => exact ⟨_, thunk_iff.mp (.abs arms)⟩
  · rintro ⟨ret,_,proof⟩
    exact .app (thunk_iff.mpr ret) ((thunk_iff (u := .bool)).mpr proof)

@[simp] theorem carry_value (e p : Expr) : (carry e p).Value ↔ e.Value := by
  simp [carry, thunk, Expr.Value]
  exact fun _ j => Fin.elim0 j

@[simp] theorem carry_rec (e p : Expr) (x) : ¬ (carry e p).RecValue x := by
  simp [carry, Expr.RecValue]

/-- The arithmetic result receives a single monomorphic index before
    either inequality is checked. Only the two comparisons and the
    return refer to the temporary name. -/
def bounded (w : Nat) (e : Expr) : Expr :=
  .letIn (.bind 0) e
    (carry (.var 0)
      (.assertLe (.lit (-(2^w))) (.var 0)
        (.assertLe (.var 0) (.lit (2^w - 1)) (.var 0))))

variable {inv : Invariant} {Γ : Env} {e : Expr} {t : Ty} {c : Bool} {w : Nat}

theorem bounded_iff :
    Typed inv c Γ (bounded w e) t ↔
      ∃ n, t = .int n ∧ Fits w n ∧ Typed inv false Γ e (.int n) := by
  constructor
  · intro h
    cases h with
    | letIn val arm =>
      cases arm with
      | arm _ body =>
        cases body _ (.bind 0 _) (by intro h; cases h) with
        | guards _ _ _ _ go =>
          obtain ⟨ret,_,proof⟩ := carry_iff.mp (go (fun j => Fin.elim0 j))
          cases proof with
          | assertLe lo temp le rest =>
            cases lo
            cases temp with
            | var first =>
              cases rest with
              | assertLe temp hi lt _ =>
                cases temp with
                | var second =>
                  cases hi
                  cases ret with
                  | var last =>
                    simp only [Env.extend, List.lookup_cons, beq_self_eq_true, if_true] at first second last
                    cases first
                    cases second
                    exact ⟨_, last, ⟨le, by omega⟩, val⟩
  · rintro ⟨n,rfl,⟨lo,hi⟩,h⟩
    refine .letIn h (.arm (.inr (.bind _ _)) ?_)
    intro Δ b _
    cases b
    refine .guards Fin.elim0 Fin.elim0 (fun j => Fin.elim0 j) (fun j => Fin.elim0 j) ?_
    intro _
    refine carry_iff.mpr ⟨.var rfl, .int n, ?_⟩
    exact .assertLe (.lit _) (.var (t := .int n) rfl) lo
      (.assertLe (.var (t := .int n) rfl) (.lit _) (by omega) (.var rfl))

/-- With static checks enabled, execution allows every operation.
    Otherwise we reason about the prefix before the first overflow. -/
structure Config where
  w : Nat
  static : Bool

namespace Config

def Permits (s : Config) (n : Int) := s.static = true ∨ Fits s.w n

def check (s : Config) (e : Expr) := if s.static then bounded s.w e else e

def shadow (s : Config) : Expr → Expr
  | .var x => .var x
  | .lit n => .lit n
  | .add a b => s.check (.add (s.shadow a) (s.shadow b))
  | .scale k a => s.check (.scale k (s.shadow a))
  | .ctor k args => .ctor k (fun i => s.shadow (args i))
  | .app f a => .app (s.shadow f) (s.shadow a)
  | .abs ps m l r body => .abs ps m (fun i j => s.shadow (l i j))
      (fun i j => s.shadow (r i j)) (fun i => s.shadow (body i))
  | .reject => .reject
  | .assertLe a b e => .assertLe (s.shadow a) (s.shadow b) (s.shadow e)
  | .assertEq a b e => .assertEq (s.shadow a) (s.shadow b) (s.shadow e)
  | .letIn p a e => .letIn p (s.shadow a) (s.shadow e)
  | .letRec x σ rhs e => .letRec x σ (s.shadow rhs) (s.shadow e)

@[simp] theorem no_shadow (w : Nat) (e : Expr) : (Config.mk w false).shadow e = e := by
  induction e <;> simp_all [shadow, check]

variable {s : Config}

theorem add_iff {a b : Expr} :
    Typed inv c Γ (s.shadow (.add a b)) t ↔
      ∃ m n, t = .int (m+n) ∧ (s.static = true → Fits s.w (m+n)) ∧
        Typed inv false Γ (s.shadow a) (.int m) ∧ Typed inv false Γ (s.shadow b) (.int n) := by
  rw [shadow, check]
  split
  · rename_i h
    rw [bounded_iff]
    constructor
    · rintro ⟨_,rfl,fit,add⟩
      cases add with
      | add l r => exact ⟨_,_,rfl,fun _ => fit,l,r⟩
    · rintro ⟨_,_,rfl,fit,l,r⟩
      exact ⟨_,rfl,fit h,.add l r⟩
  · rename_i h
    constructor
    · intro add
      cases add with
      | add l r => exact ⟨_,_,rfl,fun e => (h e).elim,l,r⟩
    · rintro ⟨_,_,rfl,_,l,r⟩
      exact .add l r

theorem scale_iff {a : Expr} {k : Int} :
    Typed inv c Γ (s.shadow (.scale k a)) t ↔
      ∃ m, t = .int (k*m) ∧ (s.static = true → Fits s.w (k*m)) ∧
        Typed inv false Γ (s.shadow a) (.int m) := by
  rw [shadow, check]
  split
  · rename_i h
    rw [bounded_iff]
    constructor
    · rintro ⟨_,rfl,fit,scale⟩
      cases scale with
      | scale _ l => exact ⟨_,rfl,fun _ => fit,l⟩
    · rintro ⟨_,rfl,fit,l⟩
      exact ⟨_,rfl,fit h,.scale k l⟩
  · rename_i h
    constructor
    · intro scale
      cases scale with
      | scale _ l => exact ⟨_,rfl,fun e => (h e).elim,l⟩
    · rintro ⟨_,rfl,_,l⟩
      exact .scale k l

theorem exact_result {n : Int} (permit : s.Permits n)
    (bound : s.static = true → Fits s.w n) : wrap s.w n = n :=
  wrap_iff.mpr (permit.elim bound id)

end Config
end InvarGenT.Native
