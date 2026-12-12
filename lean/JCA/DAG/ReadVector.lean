import JCA.DAG.ReadRun

namespace JCA.DAG

def Codec.Positive {α : Type} (A : Codec α) := ∀ a, 0 < (A.pack a).length

namespace Reader
variable {α : Type} {A : Codec α} {k : Nat}

def manyRate (k : Nat) := 2*k + 3

private theorem loop {s t u a b : Nat} (st : t < s)
    (left : a + k*t ≤ k*(s+1))
    (right : b + manyRate k * u ≤ manyRate k * (t+1)) :
    a+b+3 + manyRate k * u ≤ manyRate k * (s+1) := by
  have h := Nat.mul_le_mul_left k (show t+1 ≤ s from st)
  simp only [manyRate,Nat.mul_succ,Nat.add_mul,Nat.mul_assoc] at *
  omega

/-- Each successful iteration consumes a nonempty code, paying for
    one cons and two later vector passes. A malformed stream can fail
    only once. The rate does not depend on the requested length. -/
def many (p : Reader A.read k) (pos : A.Positive) :
    (n : Nat) → Reader (A.many n) (manyRate k)
  | 0, s => ⟨some ([],s),1,rfl,Nat.le_refl _,by
      rw [remaining,Nat.mul_succ]; unfold manyRate; omega⟩
  | n+1, s =>
    let first := p s
    match e : first.parsed with
    | none =>
      ⟨none,first.ticks+1,by simp [Codec.many,← first.correct,e],Nat.zero_le _,by
        have h := first.bound
        simp only [e,remaining,manyRate,Nat.mul_zero,Nat.add_zero,Nat.add_mul,
          Nat.mul_assoc,Nat.mul_succ] at *
        omega⟩
    | some (a,t) =>
      let tail := many p pos n t
      let out := tail.parsed.map (fun y => (a::y.1,y.2))
      have less : t.length < s.length := by
        have eq := (A.spec ..).mp (first.correct.symm.trans e)
        have h := pos a
        rw [eq,List.length_append]
        omega
      have same : remaining out = remaining tail.parsed := by
        unfold out; cases tail.parsed <;> rfl
      ⟨out,first.ticks+tail.ticks+3,by
        simp only [Codec.many,← first.correct,e,out,← tail.correct,Option.bind_eq_bind,Option.bind]
        cases tail.parsed <;> rfl,
        by rw [same]; exact Nat.le_trans tail.suffix (Nat.le_of_lt less),
        by
          rw [same]
          exact loop less (by simpa only [e,remaining] using first.bound) tail.bound⟩

def vecRate (k : Nat) := manyRate k + 1 + 1

def vec (p : Reader A.read k) (pos : A.Positive) (n : Nat) :
    Reader (A.vec n).read (vecRate k) :=
  seq (β := Vector α n) (l := 1) (many p pos n)
    (fun xs t => if h : xs.length = n then some (⟨xs.toArray,by simpa using h⟩,t) else none)
    (fun xs t => ⟨if h : xs.length = n then some (⟨xs.toArray,by simpa using h⟩,t) else none,
      1,rfl,by split <;> simp [remaining],by split <;> simp [remaining,Nat.add_comm]⟩)

theorem positive_index (n : Nat) : (Codec.index n).Positive := by
  intro i
  change 0 < (Codec.nat.pack i.val).length
  simp

def pointers (k n : Nat) : Reader ((Codec.index k).vec n).read (vecRate 3) :=
  vec (index k) (positive_index k) n

end Reader
end JCA.DAG
