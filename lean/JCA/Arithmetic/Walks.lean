import Std

namespace JCA.Arithmetic

variable {d n p : Nat} {E : Fin d → Fin d → Prop} {u v w : Fin d}

def Walk (E : Fin d → Fin d → Prop) (n : Nat) (u v : Fin d) :=
  ∃ a : Nat → Fin d, a 0 = u ∧ a n = v ∧ ∀ k < n, E (a k) (a (k+1))

namespace Walk

theorem nil (u : Fin d) : Walk E 0 u u := ⟨fun _ => u,rfl,rfl,by simp⟩

theorem zero_iff : Walk E 0 u v ↔ u = v := by
  constructor
  · rintro ⟨a,left,right,_⟩
    exact left.symm.trans right
  · rintro rfl; exact nil _

theorem segment {a : Nat → Fin d} (steps : ∀ k < n, E (a k) (a (k+1)))
    {i j : Nat} (le : i ≤ j) (last : j ≤ n) : Walk E (j-i) (a i) (a j) := by
  refine ⟨fun k => a (i+k),rfl,congrArg a (Nat.add_sub_of_le le),?_⟩
  intro k hk
  exact steps (i+k) (by omega)

theorem append (a : Walk E n u v) (b : Walk E p v w) : Walk E (n+p) u w := by
  obtain ⟨f,l,r,h⟩ := a
  obtain ⟨g,l',r',h'⟩ := b
  let c := fun k => if k < n then f k else g (k-n)
  have left (i : Nat) (le : i ≤ n) : c i = f i := by
    unfold c
    split
    · rfl
    · rw [show i = n by omega,Nat.sub_self,r,l']
  have right (i : Nat) (le : n ≤ i) : c i = g (i-n) :=
    if_neg (Nat.not_lt_of_le le)
  refine ⟨c,(left 0 (Nat.zero_le _)).trans l,?_,?_⟩
  · rw [right _ (by omega),Nat.add_sub_cancel_left,r']
  · intro k lt
    by_cases small : k < n
    · rw [left _ (by omega),left _ (by omega)]
      exact h k small
    · rw [right _ (by omega),right _ (by omega),show k+1-n = (k-n)+1 by omega]
      exact h' _ (by omega)

theorem single (edge : E u v) : Walk E 1 u v := by
  refine ⟨fun k => if k = 0 then u else v,rfl,rfl,?_⟩
  intro k lt
  have : k = 0 := by omega
  subst k
  exact edge

theorem snoc : Walk E (n+1) u v ↔ ∃ w, Walk E n u w ∧ E w v := by
  constructor
  · rintro ⟨a,rfl,rfl,steps⟩
    exact ⟨a n,⟨a,rfl,rfl,fun k lt => steps k (by omega)⟩,steps n (by omega)⟩
  · rintro ⟨w,path,edge⟩
    exact path.append (single edge)

theorem pump (loop : Walk E p u u) (k : Nat) : Walk E (p*k) u u := by
  induction k with
  | zero => rw [Nat.mul_zero]; exact nil u
  | succ k ih => rw [Nat.mul_succ]; exact ih.append loop

private theorem pigeonhole (n : Nat) (f : Nat → Nat) (small : ∀ i ≤ n, f i < n) :
    ∃ i j, i < j ∧ j ≤ n ∧ f i = f j := by
  induction n generalizing f with
  | zero => have := small 0 (by omega); omega
  | succ n ih =>
    apply Classical.byContradiction
    intro none
    have diff (i : Nat) (le : i ≤ n) : f i ≠ f (n+1) :=
      fun eq => none ⟨i,n+1,by omega,by omega,eq⟩
    let g := fun i => if f i = n then f (n+1) else f i
    have bound (i : Nat) (le : i ≤ n) : g i < n := by
      have a := small i (by omega)
      have b := small (n+1) (by omega)
      have c := diff i le
      unfold g
      split <;> omega
    obtain ⟨i,j,lt,le,eq⟩ := ih g bound
    apply none
    refine ⟨i,j,lt,by omega,?_⟩
    have a := diff i (by omega)
    have b := diff j le
    unfold g at eq
    split at eq <;> split at eq <;> omega

/-- A repeat in the product graph of vertices and residues. -/
private theorem colored (a : Nat → Fin d) (pos : 0 < p) :
    ∃ i j, i < j ∧ j ≤ d*p ∧ a i = a j ∧ i%p = j%p := by
  let f := fun k => (a k).val + d*(k%p)
  have bound (k : Nat) (_ : k ≤ d*p) : f k < d*p := by
    have h := Nat.mul_le_mul_left d (show k%p + 1 ≤ p from Nat.mod_lt k pos)
    rw [Nat.mul_succ] at h
    unfold f
    omega
  obtain ⟨i,j,lt,le,eq⟩ := pigeonhole _ f bound
  have val := congrArg (fun x => x%d) eq
  simp only [f,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (a i).isLt,
    Nat.mod_eq_of_lt (a j).isLt] at val
  refine ⟨i,j,lt,le,Fin.ext val,?_⟩
  apply Nat.eq_of_mul_eq_mul_left (show 0 < d from Nat.lt_of_le_of_lt (Nat.zero_le _) (a i).isLt)
  unfold f at eq
  omega

private theorem add_residue {x y z w : Nat} (a : x%p = y%p) (b : z%p = w%p) :
    (x+z)%p = (y+w)%p := by
  rw [Nat.add_mod x z,Nat.add_mod y w,a,b]

theorem shorten (h : Walk E n u v) (pos : 0 < p) :
    ∃ m < d*p, m%p = n%p ∧ Walk E m u v := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases short : n < d*p
    · exact ⟨n,short,rfl,h⟩
    obtain ⟨a,l,r,steps⟩ := h
    obtain ⟨i,j,lt,le,eq,res⟩ := colored a pos
    have initial : Walk E i u (a i) := ⟨a,l,rfl,fun k hk => steps k (by omega)⟩
    have final := segment steps (show j ≤ n by omega) (Nat.le_refl _)
    rw [← eq,r] at final
    obtain ⟨m,bound,cong,path⟩ := ih (i+(n-j)) (by omega) (initial.append final)
    refine ⟨m,bound,cong.trans ?_,path⟩
    have := add_residue res (show (n-j)%p = (n-j)%p from rfl)
    rwa [Nat.add_sub_of_le (by omega : j ≤ n)] at this

private theorem difference {m n : Nat} (le : m ≤ n) (same : m%p = n%p) :
    ∃ k, m + p*k = n := by
  have a := Nat.mod_add_div m p
  have b := Nat.mod_add_div n p
  exact ⟨n/p - m/p,by rw [Nat.mul_sub]; omega⟩

/-- A long walk can be shortened to a prescribed length N. We only
    need congruence modulo each possible short cycle length.
    Keep the initial i steps up to a repeat within the first d edges.
    The cycle length p then satisfies i+p ≤ d. Shortening the suffix
    alone gives length < i+dp ≤ d² before pumping. -/
theorem prescribe {N : Nat} (long : Walk E n u v) (enough : d ≤ n)
    (large : d*d ≤ N) (same : ∀ p, 0 < p → p ≤ d → n%p = N%p) :
    Walk E N u v := by
  obtain ⟨a,l,r,steps⟩ := long
  obtain ⟨i,j,lt,le,eq⟩ := pigeonhole d (fun k => (a k).val) (fun k _ => (a k).isLt)
  have rep : a i = a j := Fin.ext eq
  let p := j-i
  have pos : 0 < p := by unfold p; omega
  have early : i+p ≤ d := by unfold p; omega
  have pd : p ≤ d := by omega
  have initial : Walk E i u (a i) := ⟨a,l,rfl,fun k hk => steps k (by omega)⟩
  have loop : Walk E p (a i) (a i) := by
    have h := segment steps (Nat.le_of_lt lt) (show j ≤ n by omega)
    rw [← rep] at h
    exact h
  have final := segment steps (show i ≤ n by omega) (Nat.le_refl _)
  rw [r] at final
  obtain ⟨m,short,cong,path⟩ := final.shorten pos
  have size : i+m ≤ N := by
    have a := Nat.mul_le_mul_left d early
    have b := Nat.mul_le_mul_right i (show 1 ≤ d by omega)
    rw [Nat.mul_add] at a
    rw [Nat.one_mul] at b
    omega
  have res := add_residue (show i%p = i%p from rfl) cong
  rw [Nat.add_sub_of_le (by omega : i ≤ n),same p pos pd] at res
  obtain ⟨k,length⟩ := difference size res
  rw [← length,show i+m+p*k = i+p*k+m by omega]
  exact (initial.append (loop.pump k)).append path

end Walk

def Accepted (E : Fin d → Fin d → Prop) (start finish : Fin d → Prop) (n : Nat) :=
  ∃ u v, start u ∧ Walk E n u v ∧ finish v

private theorem multiple (d : Nat) : ∃ k > 0, ∀ p, 0 < p → p ≤ d → p ∣ k := by
  induction d with
  | zero => exact ⟨1,by decide,fun _ _ _ => by omega⟩
  | succ d ih =>
    obtain ⟨k,pos,div⟩ := ih
    refine ⟨(d+1)*k,Nat.mul_pos (by omega) pos,?_⟩
    intro p hp le
    by_cases eq : p = d+1
    · subst p; exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (div p hp (by omega)) (Nat.dvd_mul_left _ _)

/-- The final missing length of a unary nondeterministic graph
    language is strictly below the square of its vertex count. -/
theorem last_gap {start finish : Fin d → Prop} {N : Nat}
    (hole : ¬ Accepted E start finish N)
    (later : ∀ n > N, Accepted E start finish n) : N < d*d := by
  apply Nat.lt_of_not_ge
  intro large
  obtain ⟨k,pos,div⟩ := multiple d
  obtain ⟨u,v,initial,path,final⟩ := later (N+k) (by omega)
  apply hole
  refine ⟨u,v,initial,path.prescribe ?_ large ?_,final⟩
  · have : d ≤ d*d := by
      have := Nat.mul_le_mul_right d (show 1 ≤ d by have := u.isLt; omega)
      simpa using this
    omega
  · intro p hp le
    obtain ⟨t,eq⟩ := div p hp le
    rw [eq,Nat.add_mul_mod_self_left]

end JCA.Arithmetic
