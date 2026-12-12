import JCA.Colouring.Triples
import JCA.Colouring.Names

/- A smaller fixed premise for the second reduction. Each of three
   early input variables carries an exact-one triple with tail r. -/
namespace JCA.Colouring.Three
open Pattern
variable {S X : Type} {rank : S → Nat} {k : Nat}

abbrev Idx (k : Nat) := Fin (k+5)
abbrev Env (rank : S → Nat) (k : Nat) := Val rank (k+5)
abbrev Terms (rank : S → Nat) (k : Nat) := Bodies rank (k+5)

def h (k : Nat) (j : Fin 3) : Idx k := ⟨j.val,by omega⟩
def x (v : Fin k) : Idx k := ⟨3+v.val,by omega⟩
def y (k : Nat) : Idx k := ⟨k+3,by omega⟩
def r (k : Nat) : Idx k := ⟨k+4,by omega⟩
def U (k : Nat) (i : Idx k) := i.val < 3 ∨ i = r k

theorem early (j : Fin 3) : U k (h k j) ∧ h k j < y k :=
  ⟨.inl j.isLt,by simp [h,y,Fin.lt_def]; omega⟩

theorem y_output : ¬ U k (y k) := by simp [U,y,r,Fin.ext_iff]
theorem late : U k (r k) := .inr rfl
theorem output (v : Fin k) : ¬ U k (x v) := by simp [U,x,r,Fin.ext_iff]; omega

theorem before_y {i : Idx k} (univ : U k i) (lt : i < y k) : ∃ j, h k j = i := by
  rcases univ with lt | rfl
  · exact ⟨⟨i.val,lt⟩,rfl⟩
  · simp [y,r,Fin.lt_def] at lt

variable (K : Kit rank) (T : Family k)

def truth (flag : Bool) := if flag then K.two else K.atom

def bit : Tree rank → Bool
  | .node g _ => decide (rank g ≠ 0)

@[simp] theorem invert (flag : Bool) : bit (truth K flag) = flag := by
  cases flag
  · simp [truth,Kit.atom,bit,K.nullary]
  · have h := K.branching
    simp [truth,Kit.two,Kit.fork,bit,show rank K.f ≠ 0 by omega]

def triple (v : Fin 3 → Tree rank) := K.fork (v 0) (K.fork (v 1) (v 2))
def tripleTerm (p : Fin 3 → Pattern rank X) := K.pair (p 0) (K.pair (p 1) (p 2))

theorem triple_inj {v w : Fin 3 → Tree rank} (eq : triple K v = triple K w) : v = w := by
  obtain ⟨a,b⟩ := K.inj eq
  obtain ⟨c,d⟩ := K.inj b
  funext i
  rcases Kit.cases3 i with rfl | rfl | rfl
  · exact a
  · exact c
  · exact d

@[simp] theorem eval_triple (p : Fin 3 → Pattern rank X) (θ : X → Tree rank) :
    (tripleTerm K p).eval θ = triple K (fun i => (p i).eval θ) := by
  simp [tripleTerm,triple]

def label (j : Fin 3) := triple K (fun i => truth K (decide (i = j)))

/-- One equality between two lists of length three. -/
def D (k : Nat) : Constraint rank (Idx k) :=
  [⟨K.pack ((indices 3).map fun j => hole (h k j)),
    K.pack ((indices 3).map fun j => K.pair (lift (label K j)) (hole (r k)))⟩]

def C : Constraint rank (Idx k) :=
  [⟨hole (y k), K.pack (T.map fun p =>
    K.pair (tripleTerm K (fun i => hole (x (p i)))) (hole (r k)))⟩]

def Answer := One (U k) (D K k) (C K T)

theorem shape : (D K k).length = 1 ∧ (C K T).length = 1 := ⟨rfl,rfl⟩

theorem pre (g : Env rank k) :
    Holds (D K k) g ↔ ∀ j, g (h k j) = K.fork (label K j) (g (r k)) := by
  simp only [Holds,D,List.forall_mem_singleton,Kit.eval_pack,List.map_map,Function.comp_def,
    eval,Kit.eval_pair,eval_lift]
  constructor
  · exact fun eq j => K.map_inj eq j (mem_indices j)
  · intro eq; simp only [eq]

theorem post (g : Env rank k) :
    Holds (C K T) g ↔ g (y k) = K.seq (T.map fun p =>
      K.fork (triple K (fun i => g (x (p i)))) (g (r k))) := by
  simp [Holds,C,eval,List.map_map,Function.comp_def]

/-- Four public input names, independent of the graph. -/
def template : Constraint rank (Option (Fin 3)) :=
  [⟨K.pack ((indices 3).map fun j => hole (some j)),
    K.pack ((indices 3).map fun j => K.pair (lift (label K j)) (hole none))⟩]

def name (k : Nat) : Option (Fin 3) → Idx k
  | some j => h k j
  | none => r k

theorem distinct (k : Nat) {i j : Option (Fin 3)} (eq : name k i = name k j) : i = j := by
  cases i <;> cases j <;> simp [name,h,r,Fin.ext_iff] at * <;> omega

theorem inputs (i : Option (Fin 3)) : U k (name k i) := by
  cases i with
  | some j => exact (early j).1
  | none => exact late

theorem pack_sub {Y : Type} (ts : List (Pattern rank X)) (f : X → Pattern rank Y) :
    (K.pack ts).sub f = K.pack (ts.map (sub f)) := by
  induction ts <;> simp_all [Kit.pack,renamed_pair]

theorem fixed (k : Nat) :
    D K k = (template K).map (Eqn.map (fun i => hole (name k i))) := by
  simp [D,template,Eqn.map,pack_sub,List.map_map,Function.comp_def,renamed_pair,sub,name]

theorem input_only (e : Eqn rank (Idx k)) (mem : e ∈ D K k) (i : Idx k)
    (occ : occurs i e.lhs ∨ occurs i e.rhs) : U k i := by
  rw [fixed] at mem
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp mem
  simp only [Eqn.map,occurs_sub,occurs] at occ
  rcases occ with ⟨j,_,rfl⟩ | ⟨j,_,rfl⟩ <;> exact inputs j

end JCA.Colouring.Three
