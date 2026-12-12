import InvarGenT.Shared.Safety

namespace InvarGenT.Runtime.Shared

/-- A service accepts zero. An instance of its written scheme specifies
    a key. Its return package hides an integer payload. -/
structure Service where
  pre : Int → Prop
  post : Int → Int → Prop

namespace Service
variable (s : Service)

def packet (k : Int) := Ty.data 1 [] [k]

def ctor : Ctor where
  arity := 1
  Public := Int
  Hidden := Int
  guard := s.post
  result := packet
  datatype _ := ⟨_,_,_,rfl⟩
  field _ z _ := .int z

def pat := Pat.ctor s.ctor fun _ => .bind 1

def scheme : Scheme := fun t => ∃ k, s.pre k ∧ t = .arr (.int 0) (packet k)
def globals : Env := fun x => if x = 0 then s.scheme else fun _ => False
def request := Expr.app (.var 0) (.lit 0)
def payload := Expr.var 1
def test := Expr.assertLe payload (.lit 0) (.assertLe (.lit 0) payload payload)
def client := Expr.letIn s.pat request test

theorem fits (k) : s.pat.Fits (packet k) :=
  .ctor (k := s.ctor) k (fun _ _ _ => .bind ..)

theorem binds (k) (Δ) : s.pat.Binds (packet k) Δ ↔
    ∃ z : Int, s.post k z ∧ Δ = [(1,.int z)] := by
  constructor
  · intro ok
    cases ok with
    | ctor _ z fields post binds =>
      have single (i) : fields i = [(1,.int z)] := by
        have h := binds i
        generalize fields i = v at h ⊢
        cases h
        rfl
      exact ⟨z, post, by simp [gather,single,ctor]⟩
  · rintro ⟨z,post,rfl⟩
    exact .ctor (k := s.ctor) k z (fun _ => [(1,.int z)]) post (fun _ => .bind ..)

theorem use_iff {inv c t} :
    Typed inv c s.globals request t ↔ ∃ k, s.pre k ∧ t = packet k := by
  constructor
  · intro h
    cases h with
    | app f x =>
      cases x
      cases f with
      | var eq =>
        obtain ⟨k,pre,e⟩ := eq
        exact ⟨k,pre,(Ty.arr.inj e).2⟩
  · rintro ⟨k,pre,rfl⟩
    exact .app (.var ⟨k,pre,rfl⟩) (.lit 0)

theorem test_iff {inv c z Γ} :
    Typed inv c (Env.extend Γ [(1,.int z)]) test (.int 0) ↔ z = 0 := by
  constructor
  · intro ok
    cases ok with
    | assertLe _ _ _ e =>
      cases e with
      | assertLe _ _ _ ret =>
        cases ret with
        | var h => exact (Ty.int.inj h).symm
  · intro eq
    subst z
    exact .assertLe (.var rfl) (.lit _) (Int.le_refl _)
      (.assertLe (.lit _) (.var rfl) (Int.le_refl _) (.var rfl))

theorem original (inv c) :
    Typed inv c s.globals s.client (.int 0) ↔
      ∃ k, s.pre k ∧ ∀ z, s.post k z → z = 0 := by
  constructor
  · intro ok
    cases ok with
    | letIn rhs clause =>
      obtain ⟨k,pre,rfl⟩ := (s.use_iff.mp rhs)
      refine ⟨k,pre,fun z post => ?_⟩
      cases clause with
      | arm _ body =>
        cases body _ ((s.binds k _).mpr ⟨z,post,rfl⟩) (by simp [Facts]) with
        | guards _ _ _ _ go => exact test_iff.mp (go (fun j => Fin.elim0 j))
  · rintro ⟨k,pre,all⟩
    refine .letIn (s.use_iff.mpr ⟨k,pre,rfl⟩) (.arm (.inr (s.fits k)) ?_)
    intro Δ bind _
    obtain ⟨z,post,rfl⟩ := (s.binds k Δ).mp bind
    exact .guards Fin.elim0 Fin.elim0 (fun j => Fin.elim0 j) (fun j => Fin.elim0 j)
      (fun _ => test_iff.mpr (all _ post))

end Service
end InvarGenT.Runtime.Shared
