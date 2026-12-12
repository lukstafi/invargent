import JCA.DAG.Bits

namespace JCA.DAG
abbrev Parse (α : Type) := Bits → Option (α × Bits)

def remaining {α : Type} : Option (α × Bits) → Nat
  | none => 0
  | some (_,t) => t.length

/-- Successful reads leave the suffix's credit available for the next
    field. A failed read may spend the whole budget. -/
structure ReadRun {α : Type} (f : Parse α) (k : Nat) (s : Bits) where
  parsed : Option (α × Bits)
  ticks : Nat
  correct : parsed = f s
  suffix : remaining parsed ≤ s.length
  bound : ticks + k * remaining parsed ≤ k * (s.length + 1)

abbrev Reader {α : Type} (f : Parse α) (k : Nat) := ∀ s, ReadRun f k s

namespace Reader
variable {α β : Type} {f : Parse α} {k l : Nat}

private theorem chain {s t u a b : Nat} (st : t ≤ s) (tu : u ≤ t)
    (left : a + k*t ≤ k*(s+1)) (right : b + l*u ≤ l*(t+1)) :
    a + b + 1 + (k+l+1)*u ≤ (k+l+1)*(s+1) := by
  have h := Nat.mul_le_mul_left k tu
  have e := Nat.mul_le_mul_left l st
  simp only [Nat.add_mul,Nat.one_mul,Nat.mul_succ] at *
  omega

def seq (p : Reader f k) (g : α → Parse β) (q : ∀ a, Reader (g a) l) :
    Reader (fun s => do let (a,t) ← f s; g a t) (k+l+1) := fun s =>
  let x := p s
  match e : x.parsed with
  | none =>
    ⟨none,x.ticks+1,by simp [← x.correct,e],Nat.zero_le _,by
      have h := x.bound
      simp only [e,remaining,Nat.mul_zero,Nat.add_zero,Nat.add_mul,Nat.one_mul] at *
      omega⟩
  | some (a,t) =>
    let y := q a t
    have st : t.length ≤ s.length := by simpa only [e,remaining] using x.suffix
    ⟨y.parsed,x.ticks+y.ticks+1,by simp [← x.correct,e,y.correct],
      Nat.le_trans y.suffix st,chain st y.suffix (by simpa only [e,remaining] using x.bound) y.bound⟩

def mapped (p : Reader f k) (g : α → β) :
    Reader (fun s => (f s).map fun x => (g x.1,x.2)) (k+1) := fun s =>
  let x := p s
  let out := x.parsed.map fun y => (g y.1,y.2)
  have same : remaining out = remaining x.parsed := by
    unfold out; cases x.parsed <;> rfl
  ⟨out,x.ticks+1,by simp [out,x.correct],by rw [same]; exact x.suffix,by
    have h := x.bound
    have d := x.suffix
    rw [same,Nat.succ_mul,Nat.succ_mul]
    omega⟩

def success (x : α) : Reader (fun s => some (x,s)) 1 := fun s =>
  ⟨some (x,s),1,rfl,Nat.le_refl _,by simp [remaining,Nat.add_comm]⟩

def failure : Reader (α := α) (fun _ => none) 1 := fun _ =>
  ⟨none,1,rfl,Nat.zero_le _,by simp [remaining]⟩

def tally : (a : Nat) → Reader (Codec.tally a) 1
  | _, [] => ⟨none,1,rfl,Nat.zero_le _,by decide⟩
  | a, false::s => ⟨some (a,s),1,rfl,Nat.le_succ _,by simp [remaining]; omega⟩
  | a, true::s =>
    let next := tally (a+1) s
    ⟨next.parsed,next.ticks+1,next.correct,Nat.le.step next.suffix,by
      have h := next.bound
      simp only [List.length_cons,Nat.one_mul] at *
      omega⟩

def nat : Reader Codec.nat.read 1 := tally 0

def index (n : Nat) : Reader (Codec.index n).read 3 :=
  seq (β := Fin n) (l := 1) nat (fun i t => if h : i < n then some (⟨i,h⟩,t) else none)
    (fun i => by
      by_cases h : i < n
      · simp only [dif_pos h]; exact success _
      · simp only [dif_neg h]; exact failure)

end Reader
end JCA.DAG
