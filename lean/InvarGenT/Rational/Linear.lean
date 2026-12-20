import InvarGenT.Rational.Axis

namespace InvarGenT.Rational

/-- Free coordinates use de Bruijn indices. Each numeric binder pushes
    the newest coordinate to index zero. -/
def push {X : Type} (x : X) (ρ : Nat → X) : Nat → X
  | 0 => x
  | n+1 => ρ n

inductive Linear where
  | zero
  | var (n : Nat)
  | plus (s t : Linear)
  | scale (k : Int) (s : Linear)
deriving DecidableEq, Repr

namespace Linear
variable {A B : Axis}

def eval (A : Axis) (ρ : Nat → A.V) : Linear → A.V
  | .zero => A.cast 0
  | .var n => ρ n
  | .plus s t => A.add (eval A ρ s) (eval A ρ t)
  | .scale k s => A.mul k (eval A ρ s)

def coeff : Linear → Int
  | .zero => 0
  | .var 0 => 1
  | .var (_+1) => 0
  | .plus s t => coeff s + coeff t
  | .scale k s => k * coeff s

def tail : Linear → Linear
  | .zero | .var 0 => .zero
  | .var (n+1) => .var n
  | .plus s t => .plus s.tail t.tail
  | .scale k s => .scale k s.tail

theorem separate (s : Linear) (x : A.V) (ρ : Nat → A.V) :
    s.eval A (push x ρ) = A.add (A.mul s.coeff x) (s.tail.eval A ρ) := by
  induction s with
  | zero => simp [eval,coeff,tail,A.mul_zero,A.zero]
  | var n => cases n <;> simp [eval,push,coeff,tail,A.mul_one,A.zero,A.mul_zero,A.zero_left]
  | plus s t ih jh =>
    rw [eval,ih,jh,coeff,A.add_mul,A.exchange,tail,eval]
  | scale k s ih =>
    rw [eval,ih,A.mul_add,A.mul_mul,coeff,tail,eval]

/-- A test against every integer threshold, recorded for a finite list
    of linear forms. This also preserves the negation of a test. -/
def Agree (A B : Axis) (ρ : Nat → A.V) (τ : Nat → B.V) (ts : List Linear) :=
  ∀ t ∈ ts, ∀ c : Int, A.le (t.eval A ρ) (A.cast c) ↔ B.le (t.eval B τ) (B.cast c)

theorem Agree.symm {ρ : Nat → A.V} {τ : Nat → B.V} {ts : List Linear}
    (h : Agree A B ρ τ ts) : Agree B A τ ρ ts := fun t m c => (h t m c).symm

theorem Agree.mono {ρ : Nat → A.V} {τ : Nat → B.V} {ts us : List Linear}
    (h : Agree A B ρ τ ts) (sub : ∀ t ∈ us, t ∈ ts) :
    Agree A B ρ τ us := fun t m => h t (sub t m)

def denominator (t : Linear) := if t.coeff = 0 then 1 else (t.coeff.natAbs : Int)

theorem positive (t : Linear) : 0 < t.denominator := by
  unfold denominator; split <;> omega

def rest (t : Linear) :=
  if t.coeff < 0 then t.tail else .scale (-1) t.tail

def offset (t : Linear) (c : Int) := if t.coeff < 0 then -c else c

/-- Endpoint of the threshold test for t at c, with a positive denominator.
    Constant tests have a dummy endpoint. -/
def endpoint (A : Axis) (ρ : Nat → A.V) (t : Linear) (c : Int) : A.V :=
  A.divide t.denominator (A.add (t.rest.eval A ρ) (A.cast (t.offset c)))

theorem neg_coeff (s : Linear) : (Linear.scale (-1) s).coeff = -s.coeff := by
  simp [Linear.coeff]

private theorem neg_tail (A : Axis) (ρ : Nat → A.V) (s : Linear) :
    (Linear.scale (-1) s).tail.eval A ρ = A.neg (s.tail.eval A ρ) := by
  simp [Linear.tail, Linear.eval, Axis.neg]

theorem endpoint_neg (A : Axis) (ρ : Nat → A.V) {s : Linear}
    (hnz : s.coeff ≠ 0) (c : Int) :
    (Linear.scale (-1) s).endpoint A ρ (-c) = s.endpoint A ρ c := by
  have hd : (Linear.scale (-1) s).denominator = s.denominator := by
    unfold Linear.denominator
    rw [neg_coeff]
    have hnz' : -s.coeff ≠ 0 := by omega
    simp [hnz, hnz']
  rw [endpoint, endpoint, hd]
  unfold Linear.rest Linear.offset
  rw [neg_coeff]
  by_cases hneg : s.coeff < 0
  · have hnot : ¬ (-s.coeff < 0) := by omega
    simp only [hneg, hnot, ↓reduceIte, Linear.eval, neg_tail,
      show -(-c) = c by omega]
    rw [← Axis.neg, A.neg_neg]
  · have hlt : -s.coeff < 0 := by omega
    simp only [hneg, hlt, ↓reduceIte, neg_tail, Linear.eval,
      show -(-c) = c by omega]
    rfl

theorem positive_test {s : Linear} (pos : 0 < s.coeff)
    (x : A.V) (ρ : Nat → A.V) (c : Int) :
    A.le (s.eval A (push x ρ)) (A.cast c) ↔ A.le x (s.endpoint A ρ c) := by
  have d : s.denominator = s.coeff := by unfold denominator; split <;> omega
  have sign := Int.not_lt.mpr (Int.le_of_lt pos)
  rw [s.separate,A.shift,A.comm (A.cast c),← A.scale pos x,endpoint,d,A.divisible pos,
    rest,offset,if_neg sign,if_neg sign,eval]
  rfl

theorem negative_test {s : Linear} (neg : s.coeff < 0)
    (x : A.V) (ρ : Nat → A.V) (c : Int) :
    A.le (s.eval A (push x ρ)) (A.cast c) ↔ A.le (s.endpoint A ρ c) x := by
  have d : s.denominator = -s.coeff := by unfold denominator; split <;> omega
  have pos : 0 < -s.coeff := by omega
  rw [s.separate,A.comm,A.shift,A.neg_mul,A.comm (A.cast c),A.shift_right,A.neg_cast,
    ← A.scale pos (s.endpoint _ _ _),endpoint,d,A.divisible pos,rest,offset,
    if_pos neg,if_pos neg]

/-- The only new forms needed by projection are pairwise crossings
    of the endpoints. The offsets stay on the integer side. -/
def crossing (s t : Linear) :=
  plus (scale t.denominator s.rest) (scale (-s.denominator) t.rest)

theorem compare_endpoints (A : Axis) (ρ : Nat → A.V) (s t : Linear) (c d : Int) :
    A.le (s.endpoint A ρ c) (t.endpoint A ρ d) ↔
      A.le ((s.crossing t).eval A ρ)
        (A.cast (s.denominator * t.offset d - t.denominator * s.offset c)) := by
  rw [← A.scale s.positive,← A.scale t.positive,A.mul_swap t.denominator s.denominator
    (t.endpoint _ _ _),endpoint,endpoint,A.divisible s.positive,A.divisible t.positive,
    A.mul_add,A.mul_add,A.mul_cast,A.mul_cast,A.compare,A.neg_cast,A.cast_add,A.neg_mul]
  rfl

def projected (ts : List Linear) :=
  ts.map tail ++ ts.flatMap (fun s => ts.map (crossing s))

theorem tail_projected {ts : List Linear} {s : Linear} (m : s ∈ ts) : s.tail ∈ projected ts :=
  List.mem_append_left _ (List.mem_map.mpr ⟨s,m,rfl⟩)

theorem crossing_projected {ts : List Linear} {s t : Linear} (m : s ∈ ts) (n : t ∈ ts) :
    s.crossing t ∈ projected ts :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨s,m,List.mem_map.mpr ⟨t,n,rfl⟩⟩)

end Linear
end InvarGenT.Rational
