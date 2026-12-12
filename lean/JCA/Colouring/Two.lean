import JCA.Colouring.Alignment

namespace JCA.Colouring.Two
open Pattern
variable {S : Type} {rank : S → Nat} {k n : Nat}

/-- Two early inputs, k proposed bits, one list and one tail per test,
    and one hidden final input. -/
abbrev Idx (k n : Nat) := Fin (k + n + n + 3)
abbrev Env (rank : S → Nat) (k n : Nat) := Val rank (k + n + n + 3)
abbrev Terms (rank : S → Nat) (k n : Nat) := Bodies rank (k + n + n + 3)

def lo (k n : Nat) : Idx k n := ⟨0,by omega⟩
def hi (k n : Nat) : Idx k n := ⟨1,by omega⟩
def x (n : Nat) (v : Fin k) : Idx k n := ⟨2+v.val,by omega⟩
def y (k : Nat) (e : Fin n) : Idx k n := ⟨2+k+e.val,by omega⟩
def tail (k : Nat) (e : Fin n) : Idx k n := ⟨2+k+n+e.val,by omega⟩
def r (k n : Nat) : Idx k n := ⟨2+k+n+n,by omega⟩
def U (k n : Nat) (i : Idx k n) := i.val < 2 ∨ i = r k n

theorem low : U k n (lo k n) := .inl (by simp [lo])
theorem high : U k n (hi k n) := .inl (by simp [hi])
theorem late : U k n (r k n) := .inr rfl

theorem x_output (v : Fin k) : ¬ U k n (x n v) := by simp [x,U,r,Fin.ext_iff]; omega
theorem y_output (e : Fin n) : ¬ U k n (y k e) := by simp [y,U,r,Fin.ext_iff]; omega
theorem tail_output (e : Fin n) : ¬ U k n (tail k e) := by simp [tail,U,r,Fin.ext_iff]; omega

theorem before_y (e : Fin n) {i : Idx k n} (univ : U k n i) (lt : i < y k e) :
    i = lo k n ∨ i = hi k n := by
  rcases univ with lt | rfl
  · simp only [lo,hi,Fin.ext_iff]; omega
  · simp only [r,y,Fin.lt_def] at lt; omega

def name (k n : Nat) : Fin 3 → Idx k n
  | 0 => lo k n
  | 1 => hi k n
  | 2 => r k n

theorem distinct (k n : Nat) {i j : Fin 3} (eq : name k n i = name k n j) : i = j := by
  rcases Kit.cases3 i with rfl | rfl | rfl <;> rcases Kit.cases3 j with rfl | rfl | rfl <;>
    first | rfl | simp [name,lo,hi,r,Fin.ext_iff] at eq <;> omega

theorem inputs (i : Fin 3) : U k n (name k n i) := by
  rcases Kit.cases3 i with rfl | rfl | rfl
  · exact low
  · exact high
  · exact late

variable (K : Kit rank) (T : Family k)

/-- One input-only premise, independent of the test family. -/
def template : Constraint rank (Fin 3) :=
  [⟨K.pair (hole 0) (hole 1),K.pair (blankTerm K (hole 2)) (blockTerm K (hole 2))⟩]

def D (k n : Nat) : Constraint rank (Idx k n) :=
  (template K).map (Eqn.map (fun i => hole (name k n i)))

def test (e : Fin T.length) := T.get e

def rhs (e : Fin T.length) : Pattern rank (Idx k T.length) :=
  let p := test T e
  write K (hole (r k T.length))
    (hole (x T.length (p 0))) (hole (x T.length (p 1))) (hole (x T.length (p 2)))
    (hole (tail k e))

def C : Constraint rank (Idx k T.length) :=
  [⟨K.pack ((indices T.length).map (fun e => hole (y k e))),
    K.pack ((indices T.length).map (rhs K T))⟩]

def Answer := One (U k T.length) (D K k T.length) (C K T)

theorem shape : (D K k T.length).length = 1 ∧ (C K T).length = 1 := ⟨rfl,rfl⟩

theorem input_only (e : Eqn rank (Idx k n)) (mem : e ∈ D K k n) (i : Idx k n)
    (occ : occurs i e.lhs ∨ occurs i e.rhs) : U k n i := by
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp mem
  simp only [Eqn.map,occurs_sub,occurs] at occ
  rcases occ with ⟨j,_,rfl⟩ | ⟨j,_,rfl⟩ <;> exact inputs j

theorem pre (g : Env rank k n) :
    Holds (D K k n) g ↔
      g (lo k n) = blank K (g (r k n)) ∧ g (hi k n) = block K (g (r k n)) := by
  rw [D,holds_map]
  simp only [template,Holds,List.forall_mem_singleton,K.eval_pair,eval,eval_blank,eval_block,name]
  constructor
  · exact K.inj
  · rintro ⟨l,h⟩; rw [l,h]

theorem post (g : Env rank k T.length) :
    Holds (C K T) g ↔ ∀ e : Fin T.length,
      g (y k e) = word K (g (r k T.length))
        (g (x T.length (test T e 0))) (g (x T.length (test T e 1)))
        (g (x T.length (test T e 2))) (g (tail k e)) := by
  simp only [C,Holds,List.forall_mem_singleton,K.eval_pack,List.map_map,Function.comp_def,
    rhs,eval_write,eval]
  constructor
  · exact fun eq e => K.map_inj eq e (mem_indices e)
  · intro eq; simp only [eq]

end JCA.Colouring.Two
