import InvarGenT.Rational.Atoms
import InvarGenT.Rational.Filter

namespace InvarGenT.Rational

/-- Even names carry rational values and odd names carry integers. -/
abbrev Env (A : Numbers) := Nat → A.V × Int

def nums {A : Numbers} (ρ : Env A) (i : Nat) := (ρ (Ref.num i).code).1
def ints {A : Numbers} (ρ : Env A) (i : Nat) := (ρ (Ref.int i).code).2

/-- The unused projection at a name is immaterial. -/
def join (A : Numbers) (r : Nat → A.V) (i : Integers) : Env A :=
  fun n => (r (n/2),i (n/2))

theorem nums_join (A : Numbers) (r : Nat → A.V) (i : Integers) : nums (join A r i) = r := by
  funext n; simp [nums,join,Ref.code]

theorem ints_join (A : Numbers) (r : Nat → A.V) (i : Integers) : ints (join A r i) = i := by
  funext n
  change i ((2*n+1)/2) = i n
  rw [show (2*n+1)/2 = n by omega]

namespace Term

def reads : Term → List Nat
  | .var v => [v.code]
  | .rat .. => []
  | .plus s t | .times s t => s.reads ++ t.reads

theorem agree (A : Numbers) (ρ τ : Env A) (s : Term) (h : ∀ x ∈ s.reads, ρ x = τ x) :
    s.eval A (nums ρ) (ints ρ) = s.eval A (nums τ) (ints τ) := by
  induction s with
  | var v =>
    cases v with
    | num => exact congrArg Prod.fst (h _ (.head _))
    | int => exact congrArg A.cast (congrArg Prod.snd (h _ (.head _)))
  | rat => rfl
  | plus s t ih jh | times s t ih jh =>
    rw [eval,eval,ih (fun _ m => h _ (List.mem_append_left _ m)),
      jh (fun _ m => h _ (List.mem_append_right _ m))]

end Term

namespace Atom

def rename (k : Nat → Nat) : Atom → Atom
  | .eq s t => .eq (s.rename k id) (t.rename k id)
  | .le s t => .le (s.rename k id) (t.rename k id)
  | .opti s t => .opti (s.rename k id) (t.rename k id)
  | .subopti s t => .subopti (s.rename k id) (t.rename k id)
  | .branch v s t y n => .branch (v.rename k id) (s.rename k id) (t.rename k id)
      (y.rename k id) (n.rename k id)
  | .integral s => .integral (s.rename k id)
  | .floor s i => .floor (s.rename k id) i

theorem rename_iff (A : Numbers) (r : Nat → A.V) (ι : Integers) (a : Atom) (k : Nat → Nat) :
    (a.rename k).holds A r ι ↔ a.holds A (r ∘ k) ι := by
  cases a <;> simp [rename,holds,Term.rename_eval] <;> rfl

def reads : Atom → List Nat
  | .eq s t | .le s t | .opti s t | .subopti s t => s.reads ++ t.reads
  | .branch v s t y n => v.reads ++ s.reads ++ t.reads ++ y.reads ++ n.reads
  | .integral s => s.reads
  | .floor s i => (Ref.int i).code :: s.reads

theorem agree (A : Numbers) (ρ τ : Env A) (a : Atom) (h : ∀ x ∈ a.reads, ρ x = τ x) :
    a.holds A (nums ρ) (ints ρ) ↔ a.holds A (nums τ) (ints τ) := by
  cases a with
  | eq s t | le s t | opti s t | subopti s t =>
    rw [holds,holds,s.agree A ρ τ (fun _ m => h _ (List.mem_append_left _ m)),
      t.agree A ρ τ (fun _ m => h _ (List.mem_append_right _ m))]
  | branch v s t y n =>
    simp only [reads,List.forall_mem_append] at h
    rw [holds,holds,v.agree A ρ τ h.1.1.1.1,s.agree A ρ τ h.1.1.1.2,
      t.agree A ρ τ h.1.1.2,y.agree A ρ τ h.1.2,n.agree A ρ τ h.2]
  | integral s => rw [holds,holds,s.agree A ρ τ h]
  | floor s i =>
    have same : ints ρ i = ints τ i := congrArg Prod.snd (h _ (.head _))
    rw [holds,holds,same,s.agree A ρ τ (fun _ m => h _ (.tail _ m))]

end Atom

/-- Arithmetic instance of the named obligation language. The world is
    trivial because this fragment has no declared lattice constants. -/
def arithmetic (A : Numbers) : Symbolic.Language where
  Val _ := A.V × Int
  base _ := (A.cast 0,0)
  World := Unit
  Atom := Atom
  reads := Atom.reads
  holds _ ρ a := Atom.holds A (nums ρ) (ints ρ) a
  local_atom _ ρ τ a h := a.agree A ρ τ h

def constants (A : Numbers) : Symbolic.Constants (arithmetic A) where
  stable _ := true
  sound _ _ _ _ _ := Iff.rfl

end InvarGenT.Rational
