import JCA.Strategy

/- One-implication reductions of FSCD prop:colouring.
   Graphs have n vertices and m indexed edges, with loops and repetitions allowed.
   Nullary and branching symbols are chosen in the target signature. -/

namespace JCA.Colouring
open Pattern

variable {S X : Type} {rank : S → Nat} {n m k : Nat}

structure Graph (n m : Nat) where
  src : Fin m → Fin n
  dst : Fin m → Fin n

def Graph.Colourable (G : Graph n m) :=
  ∃ colour : Fin n → Fin 3, ∀ e, colour (G.src e) ≠ colour (G.dst e)

/-- Both reductions use the same six ordered pairs of colours. -/
def arc (j : Fin 6) : Fin 3 × Fin 3 :=
  match j with
  | 0 => (0,1)
  | 1 => (0,2)
  | 2 => (1,0)
  | 3 => (1,2)
  | 4 => (2,0)
  | 5 => (2,1)

theorem arc_diff : ∀ j, (arc j).1 ≠ (arc j).2 := by decide

def slot (x y : Fin 3) : Fin 6 :=
  match x,y with
  | 0,1 => 0
  | 0,2 => 1
  | 1,0 => 2
  | 1,2 => 3
  | 2,0 => 4
  | _,_ => 5

theorem arc_complete : ∀ x y, x ≠ y → arc (slot x y) = (x,y) := by decide

def indices (n : Nat) := List.ofFn (fun i : Fin n => i)

@[simp] theorem mem_indices (i : Fin n) : i ∈ indices n := List.mem_ofFn.mpr ⟨i,rfl⟩
@[simp] theorem length_indices : (indices n).length = n := by simp [indices]

abbrev Term (rank : S → Nat) (k : Nat) := Pattern rank (Fin k)
abbrev Val (rank : S → Nat) (k : Nat) := Fin k → Tree rank
abbrev Bodies (rank : S → Nat) (k : Nat) := Fin k → Term rank k

def read (B : Bodies rank k) (θ : Val rank k) : Val rank k := fun i => (B i).eval θ

abbrev One (U : Fin k → Prop) (D C : Constraint rank (Fin k)) :=
  HasPrefixAnswer U (fun _ : Unit => D) (fun _ => C)

theorem one_iff (A : Alphabet rank) (U : Fin k → Prop) (D C : Constraint rank (Fin k)) :
    One U D C ↔ ∃ B : Bodies rank k, Strategy U B ∧
      (∃ θ, Holds D (read B θ)) ∧ (∀ θ, Holds D (read B θ) → Holds C (read B θ)) := by
  rw [One,term_strategy U A]
  simp only [Checks,← check_iff A,holds_map]
  rfl

structure Kit (rank : S → Nat) where
  a : S
  nullary : rank a = 0
  f : S
  branching : 2 ≤ rank f

namespace Kit
variable (K : Kit rank)

def atom : Tree rank := .node K.a (fun i => False.elim (by have := K.nullary; have := i.isLt; omega))

theorem distinct : K.a ≠ K.f := by
  intro he
  have h := K.nullary
  rw [he] at h
  have := K.branching
  omega

def alphabet : Alphabet rank := ⟨K.atom,K.a,K.f,K.distinct⟩

def fst : Fin (rank K.f) := ⟨0,by have := K.branching; omega⟩
def snd : Fin (rank K.f) := ⟨1,by have := K.branching; omega⟩

/-- Every spare child is the same ground constant, including in open terms. -/
def fork (s t : Tree rank) : Tree rank :=
  .node K.f fun j => if j.val = 0 then s else if j.val = 1 then t else K.atom

def pair (p q : Pattern rank X) : Pattern rank X :=
  .node K.f fun j => if j.val = 0 then p else if j.val = 1 then q else lift K.atom

@[simp] theorem eval_pair (p q : Pattern rank X) (θ : X → Tree rank) :
    (K.pair p q).eval θ = K.fork (p.eval θ) (q.eval θ) := by
  rw [pair,fork,eval]
  congr 1
  funext j
  split
  · rfl
  · split
    · rfl
    · exact eval_lift _ _

@[simp] theorem occurs_pair (p q : Pattern rank X) (x : X) :
    occurs x (K.pair p q) ↔ occurs x p ∨ occurs x q := by
  constructor
  · rintro ⟨i,h⟩
    dsimp only at h
    split at h
    · exact .inl h
    · split at h
      · exact .inr h
      · exact (no_lift _ _ h).elim
  · rintro (h|h)
    · exact ⟨K.fst,h⟩
    · exact ⟨K.snd,h⟩

theorem inj {s t u v : Tree rank} (h : K.fork s t = K.fork u v) : s = u ∧ t = v := by
  have e := eq_of_heq (Tree.node.inj h).2
  exact ⟨congrFun e K.fst,congrFun e K.snd⟩

@[simp] theorem atom_ne (s t : Tree rank) : K.atom ≠ K.fork s t :=
  fun h => K.distinct (Tree.node.inj h).1

@[simp] theorem fork_ne (s t : Tree rank) : K.fork s t ≠ K.atom := (K.atom_ne _ _).symm

def seq : List (Tree rank) → Tree rank
  | [] => K.atom
  | p::ps => K.fork p (seq ps)

def pack : List (Pattern rank X) → Pattern rank X
  | [] => lift K.atom
  | p::ps => K.pair p (pack ps)

@[simp] theorem eval_pack (ts : List (Pattern rank X)) (θ : X → Tree rank) :
    (K.pack ts).eval θ = K.seq (ts.map (eval θ)) := by
  induction ts <;> simp_all [pack,seq]

@[simp] theorem occurs_pack (ts : List (Pattern rank X)) (x : X) :
    occurs x (K.pack ts) ↔ ∃ t ∈ ts, occurs x t := by
  induction ts <;> simp_all [pack]

theorem seq_inj {ts us : List (Tree rank)} (h : K.seq ts = K.seq us) : ts = us := by
  induction ts generalizing us with
  | nil =>
    cases us with
    | nil => rfl
    | cons => exact (K.atom_ne _ _ h).elim
  | cons p ps ih =>
    cases us with
    | nil => exact (K.fork_ne _ _ h).elim
    | cons q qs => rw [(K.inj h).1,ih (K.inj h).2]

theorem map_inj {f g : X → Tree rank} {xs : List X}
    (h : K.seq (xs.map f) = K.seq (xs.map g)) : ∀ i ∈ xs, f i = g i := by
  have e := K.seq_inj h
  exact List.map_inj_left.mp e

end Kit
end JCA.Colouring
