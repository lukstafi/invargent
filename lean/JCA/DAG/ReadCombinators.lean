import JCA.DAG.Input
import JCA.DAG.ReadVector

namespace JCA.DAG.Reader
variable {α β : Type} {γ : α → Type} {A : Codec α} {B : Codec β}
    {k l : Nat} {f g : Parse α}

def change (p : Reader f k) (h : ∀ s, f s = g s) : Reader g k := fun s =>
  let x := p s
  ⟨x.parsed,x.ticks,x.correct.trans (h s),x.suffix,x.bound⟩

def weaken (p : Reader f k) (h : k ≤ l) : Reader f l := fun s =>
  let x := p s
  ⟨x.parsed,x.ticks,x.correct,x.suffix,by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    have le := Nat.mul_le_mul_left d x.suffix
    have ok := x.bound
    simp only [Nat.add_mul,Nat.mul_succ] at *
    omega⟩

def via (p : Reader A.read k) {wrap : α → β} {unwrap : β → α}
    {left : ∀ a, unwrap (wrap a) = a} {right : ∀ b, wrap (unwrap b) = b} :
    Reader (A.via wrap unwrap left right).read (k+1) :=
  mapped p wrap

def sigmaRate (k l : Nat) := k + (l+1) + 1

def sigma {D : ∀ a, Codec (γ a)} (p : Reader A.read k) (q : ∀ a, Reader (D a).read l) :
    Reader (Codec.sigma A D).read (sigmaRate k l) :=
  let g := fun a s => ((D a).read s).map fun y => (Sigma.mk a y.1,y.2)
  change (seq p g (fun a => mapped (q a) (Sigma.mk a))) (by
    intro s
    simp only [Codec.sigma,g]
    cases A.read s with
    | none => rfl
    | some x =>
      obtain ⟨a,t⟩ := x
      simp only [Option.bind_eq_bind,Option.bind]
      cases (D a).read t <;> rfl)

def bool : Reader Codec.bool.read 1
  | [] => ⟨none,1,rfl,Nat.zero_le _,by decide⟩
  | b::s => ⟨some (b,s),1,rfl,Nat.le_succ _,by simp [remaining]; omega⟩

def sumRate (k l : Nat) := 1 + (k+l+1) + 1

def sum (p : Reader A.read k) (q : Reader B.read l) :
    Reader (Codec.sum A B).read (sumRate k l) :=
  let g : Bool → Parse (α ⊕ β)
    | true => fun s => (B.read s).map fun x => (.inr x.1,x.2)
    | false => fun s => (A.read s).map fun x => (.inl x.1,x.2)
  let branch : ∀ b, Reader (g b) (k+l+1) := fun
    | true => weaken (mapped q (Sum.inr : β → α ⊕ β)) (by omega)
    | false => weaken (mapped p (Sum.inl : α → α ⊕ β)) (by omega)
  change (seq bool g branch) (by rintro (_|⟨_|_,s⟩) <;> rfl)

def prodRate (k l : Nat) := sigmaRate k l + 1

def prod (p : Reader A.read k) (q : Reader B.read l) :
    Reader (A.prod B).read (prodRate k l) :=
  via (sigma p (fun _ => q))

def listRate (k : Nat) := sigmaRate 1 (vecRate k) + 1

def list (p : Reader A.read k) (pos : A.Positive) :
    Reader A.list.read (listRate k) :=
  via (sigma nat (vec p pos))

end JCA.DAG.Reader
