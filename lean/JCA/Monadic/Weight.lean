import JCA.Monadic.Emit
import JCA.Unary.Lengths

namespace JCA.Monadic

variable {A C H X : Type}

def weight (s : Words.System A X) := (Unary.symbols s).length

@[simp] theorem weight_cons (l r : Words.Expr A X) (s) :
    weight ((l,r)::s) = l.length + r.length + weight s := by
  simp [weight,Unary.symbols,Nat.add_assoc]

def mass : Rows A C H → Nat
  | [] => 0
  | (l,r)::es => l.word.length + r.word.length + mass es

def Fits (d c : Table A C H X) (s : Words.System A (X ⊕ Nat)) : Prop :=
  s.length = d.length + c.length ∧
  weight s ≤ mass d + mass c + (d.length + c.length)^2

variable [DecidableEq H]

theorem mass_bound (x : H) (a : A) (e : Leaf C H) (es : Rows A C H) :
    mass (bound x [a] e es) ≤ mass es + 2 * es.length := by
  have one (t : Term A C H) : (t.bind x [a] e).word.length ≤ t.word.length + 1 := by
    obtain ⟨w,c|y⟩ := t
    · simp [Term.bind]
    · by_cases eq : y = x <;> simp [Term.bind,eq]
  induction es with
  | nil => simp [bound,mass]
  | cons p es ih =>
    obtain ⟨l,r⟩ := p
    have := one l
    have := one r
    simp only [bound,List.map_cons,List.length_cons,mass] at *
    omega

theorem squares (d c : Nat) :
    (d + 1 + c)^2 = (d+c)^2 + 2*d + 2*c + 1 := by
  simp only [Nat.add_right_comm d 1 c,Nat.pow_two,Nat.add_mul,Nat.mul_add,
    Nat.mul_one,Nat.one_mul]
  omega

def Bounded (recall : Nat → Table A C H X → Table A C H X → Branches A X) :=
  ∀ k d c s, s ∈ recall k d c → Fits d c s

theorem orient_fits {recall : Nat → Table A C H X → Table A C H X → Branches A X}
    (ih : Bounded recall) (k a b d c s) (m : s ∈ orient recall k a b d c) :
    Fits ((a,b)::d) c s := by
  unfold orient at m
  split at m
  · contradiction
  · rename_i x _
    obtain ⟨t,mt,rfl⟩ := List.mem_map.mp m
    obtain ⟨len,le⟩ := ih _ _ _ _ mt
    have bd := mass_bound x (gap k) b.leaf d
    have bc := mass_bound x (gap k) b.leaf c
    simp only [Fits,mass,List.length_cons,weight_cons,List.length_append,
      List.length_nil,squares,bound,List.length_map] at *
    omega

variable [DecidableEq C]

theorem emit_fits (fuel : Nat) : Bounded (emit (A := A) (X := X) (C := C) (H := H) fuel) := by
  induction fuel with
  | zero | succ =>
    intro k d c s m
    cases d with
    | nil =>
      rw [emit,conclude] at m
      split at m
      · obtain rfl := List.mem_singleton.mp m
        have eq : weight (c.map fun p => (p.1.word,p.2.word)) = mass c := by
          rename_i h
          clear m h
          induction c with
          | nil => rfl
          | cons p c ih => simp [mass,ih]
        simp [Fits,mass,eq]
      · contradiction
    | cons p d =>
      obtain ⟨a,b⟩ := p
      rw [emit] at m
      first
      | contradiction
      | rename_i fuel ih
        split at m
        · obtain ⟨t,mt,rfl⟩ := List.mem_map.mp m
          obtain ⟨len,le⟩ := ih _ _ _ _ mt
          simp only [Fits,List.length_cons,mass,weight_cons,squares]
          omega
        · rcases List.mem_append.mp m with left | right
          · exact orient_fits ih _ _ _ _ _ _ left
          · simpa only [Fits,List.length_cons,mass,Nat.add_comm b.word.length a.word.length]
              using orient_fits ih _ _ _ _ _ _ right

end JCA.Monadic
