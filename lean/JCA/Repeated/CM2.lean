import JCA.Repeated.Compile

/- Dudenhefner, FSCD 2022, Definition 2. Code addresses start at zero.
   A decrement jumps on success and falls through on an empty counter.
   Every address outside the code is a halting configuration. -/
namespace JCA.Repeated.CM2

inductive Op where
  | incL
  | incR
  | decL (target : Nat)
  | decR (target : Nat)
  deriving DecidableEq

abbrev Code := List Op
abbrev Point := Config Nat

variable (M : Code)

inductive Step : Point → Point → Prop
  | incL {p n m} : M[p]? = some .incL → Step ⟨p,n,m⟩ ⟨p+1,n+1,m⟩
  | incR {p n m} : M[p]? = some .incR → Step ⟨p,n,m⟩ ⟨p+1,n,m+1⟩
  | decL {p n m q} : M[p]? = some (.decL q) → Step ⟨p,n+1,m⟩ ⟨q,n,m⟩
  | decR {p n m q} : M[p]? = some (.decR q) → Step ⟨p,n,m+1⟩ ⟨q,n,m⟩
  | zeroL {p m q} : M[p]? = some (.decL q) → Step ⟨p,0,m⟩ ⟨p+1,0,m⟩
  | zeroR {p n q} : M[p]? = some (.decR q) → Step ⟨p,n,0⟩ ⟨p+1,n,0⟩

inductive Path : Point → Point → Prop
  | same (x) : Path x x
  | more {x y z} : Step M x y → Path y z → Path x z

def Terminates (x : Point) := ∃ y, Path M x y ∧ M[y.state]? = none

abbrev Address := Fin (M.length+1)

def addr (p : Nat) : Address M := ⟨min p M.length,by omega⟩

def view (v : Point) : Config (Address M) := ⟨addr M v.state,v.left,v.right⟩

def instruction (p : Nat) : Option Op → Instruction (Address M)
  | none => .halt
  | some .incL => .incL (addr M (p+1))
  | some .incR => .incR (addr M (p+1))
  | some (.decL q) => .testL (addr M (p+1)) (addr M q)
  | some (.decR q) => .testR (addr M (p+1)) (addr M q)

def program : Program (Address M) where
  entry := addr M 0
  code i := instruction M i.val M[i.val]?

theorem at_addr (p : Nat) : (program M).code (addr M p) = instruction M p M[p]? := by
  by_cases le : p ≤ M.length
  · simp [program,addr,Nat.min_eq_left le]
  · have small : M.length ≤ p := by omega
    simp [program,addr,Nat.min_eq_right small,List.getElem?_eq_none small,
      List.getElem?_eq_none (Nat.le_refl M.length),instruction]

theorem advance {x y : Point} (h : Step M x y) :
    (program M).next (view M x) = some (view M y) := by
  cases h <;> rename_i eq <;> simp [Program.next,view,at_addr,eq,instruction,Instruction.next]

theorem active (x : Point) :
    M[x.state]? = none ∨ ∃ y, Step M x y := by
  obtain ⟨p,n,m⟩ := x
  cases e : M[p]? with
  | none => exact .inl rfl
  | some op =>
    apply Or.inr
    cases op with
    | incL => exact ⟨_,.incL e⟩
    | incR => exact ⟨_,.incR e⟩
    | decL => cases n; exact ⟨_,.zeroL e⟩; exact ⟨_,.decL e⟩
    | decR => cases m; exact ⟨_,.zeroR e⟩; exact ⟨_,.decR e⟩

theorem stopped (x : Point) (out : M[x.state]? = none) :
    (program M).next (view M x) = none := by
  simp [Program.next,view,at_addr,out,instruction,Instruction.next]

theorem exact_run (x : Point) :
    (program M).Halts (view M x) ↔ Terminates M x := by
  constructor
  · intro h
    generalize e : view M x = v at h
    induction h generalizing x with
    | done last =>
      rcases active M x with stop|⟨y,a⟩
      · exact ⟨x,.same _,stop⟩
      · rw [← e,advance M a] at last; contradiction
    | more step _ ih =>
      rcases active M x with stop|⟨y,a⟩
      · exact ⟨x,.same _,stop⟩
      · rw [← e,advance M a] at step
        obtain ⟨z,p,hit⟩ := ih y (Option.some.inj step)
        exact ⟨z,.more a p,hit⟩
  · rintro ⟨y,path,out⟩
    induction path with
    | same => exact .done (stopped M _ out)
    | more a _ ih => exact .more (advance M a) (ih out)

end JCA.Repeated.CM2
