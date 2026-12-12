import JCA.Stacks.Charge
import JCA.Stacks.CostBound

namespace JCA.Stacks

def Fits {S : Type} (limit : Nat) (x : Counter.Config S) :=
  x.a < limit ∧ x.b < limit ∧ x.c < limit

theorem Fits.mono {S : Type} {x : Counter.Config S} {k l} (f : Fits k x) (le : k ≤ l) :
    Fits l x :=
  ⟨Nat.lt_of_lt_of_le f.1 le,Nat.lt_of_lt_of_le f.2.1 le,Nat.lt_of_lt_of_le f.2.2 le⟩

variable {Q A : Type} (c : Codec A)

theorem Op.pending_bound (op : Op A) {xs : List A} {h : Nat} (le : xs.length ≤ h) :
    op.pending c (op.start c) (c.pack xs) 0 < c.base^(h+1) := by
  cases op with
  | push a => exact c.under (xs := a::xs) (Nat.succ_le_succ le)
  | pop _ | stay | empty => exact c.under (Nat.le_succ_of_le le)

variable {c} {M : List (Edge Q A)} {initial : Config Q A} {n k : Nat}

theorem Open.bound {i p a b t} (h : Open c M initial n k i p a b t) :
    a < c.base^(initial.height+n) ∧ b < c.base^(initial.height+n) ∧
      t < c.base^(initial.height+n) := by
  obtain ⟨m,l,xs,ys,rfl,r,rfl,_,eq,cap,_⟩ := h
  have le := height r.path
  rw [height_side] at le
  have pending := Op.pending_bound c (M.get i).op (Nat.max_le.mp le).1
  rw [eq] at pending
  rw [← Nat.add_assoc initial.height m 1]
  exact ⟨Nat.lt_of_le_of_lt (Op.active_le ..) pending,
    c.under (Nat.le_succ_of_le (Nat.max_le.mp le).2),Nat.lt_of_le_of_lt cap pending⟩

theorem Ledger.fits {x} (h : Ledger c M initial n k x) : Fits (c.base^(initial.height+n)) x := by
  obtain ⟨q,a,b,t⟩ := x
  cases q with
  | main q =>
    obtain ⟨rfl,xs,ys,r,rfl,rfl⟩ := h
    have le := Nat.max_le.mp (height r.path)
    exact ⟨c.under le.1,c.under le.2,Nat.pow_pos c.positive⟩
  | inside i p =>
    simp only [Ledger] at h
    have bound := Open.bound h
    cases eq : (M.get i).side
    · rw [eq] at bound
      exact bound
    · rw [eq] at bound
      exact ⟨bound.2.1,bound.1,bound.2.2⟩

end JCA.Stacks
