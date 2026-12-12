import JCA.Colouring.Readers

/- FSCD prop:colouring (2). If dataFirst is false, all vertex outputs
   follow six inputs and precede the final universal. If true, all
   vertex data precede the six inputs. -/
namespace JCA.Colouring.Six
open Pattern
variable {S : Type} {rank : S → Nat} {n m : Nat}

abbrev Idx (n : Nat) := Fin (n + 8)
abbrev Terms (rank : S → Nat) (n : Nat) := Bodies rank (n + 8)
abbrev Env (rank : S → Nat) (n : Nat) := Val rank (n + 8)

def offset (n : Nat) (dataFirst : Bool) := if dataFirst then n else 0
def h (n : Nat) (dataFirst : Bool) (j : Fin 6) : Idx n :=
  ⟨offset n dataFirst + j.val,by unfold offset; split <;> omega⟩
def y (n : Nat) : Idx n := ⟨n+6,by omega⟩
def r (n : Nat) : Idx n := ⟨n+7,by omega⟩
def x (dataFirst : Bool) (v : Fin n) : Idx n :=
  ⟨if dataFirst then v.val else v.val+6,by split <;> omega⟩

def U (n : Nat) (dataFirst : Bool) (i : Idx n) :=
  (offset n dataFirst ≤ i.val ∧ i.val < offset n dataFirst + 6) ∨ i = r n

variable (b : Bool)

theorem early (j : Fin 6) : U n b (h n b j) ∧ h n b j < y n := by
  simp only [U,h,offset,y,Fin.lt_def]
  split <;> omega

theorem y_output : ¬ U n b (y n) := by
  simp only [U,y,r,Fin.ext_iff,offset]
  split <;> omega

theorem late : U n b (r n) := .inr rfl

theorem vertex_output (v : Fin n) : ¬ U n b (x b v) := by
  cases b <;> simp [U,x,r,offset,Fin.ext_iff] <;> omega

theorem first_six (i : Idx n) : U n false i ↔ i.val < 6 ∨ i.val = n+7 := by
  simp [U,offset,Fin.ext_iff,r]

theorem after_data (i : Idx n) :
    U n true i ↔ (n ≤ i.val ∧ i.val < n+6) ∨ i.val = n+7 := by
  simp [U,offset,Fin.ext_iff,r]

theorem before_y (i : Idx n) (hi : U n b i) (lt : i < y n) :
    ∃ j, h n b j = i := by
  rcases hi with ⟨lo,up⟩ | rfl
  · exact ⟨⟨i.val - offset n b,by omega⟩, Fin.ext (Nat.add_sub_of_le lo)⟩
  · simp [r,y,Fin.lt_def] at lt

variable (K : Kit rank) (G : Graph n m)

/-- In the paper's ∀⁶∃*∀ version the six premise equations have
    the same left-hand variables for every graph. -/
def D (n : Nat) : Constraint rank (Idx n) :=
  (indices 6).map fun j => ⟨hole (h n b j), K.pair (lift (K.raw j)) (hole (r n))⟩

def C : Constraint rank (Idx n) :=
  [⟨hole (y n), K.pack ((indices m).map fun e =>
    K.pair (K.pair (hole (x b (G.src e))) (hole (x b (G.dst e)))) (hole (r n)))⟩]

theorem shape : (D b K n).length = 6 ∧ (C b K G).length = 1 := by simp [D,C]

theorem input_only (eq : Eqn rank (Idx n)) (mem : eq ∈ D b K n) (i : Idx n)
    (occ : occurs i eq.lhs ∨ occurs i eq.rhs) : U n b i := by
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp mem
  simp only [K.occurs_pair,no_lift,occurs,false_or] at occ
  rcases occ with rfl | rfl
  · exact (early b j).1
  · exact late b

theorem pre (g : Env rank n) :
    Holds (D b K n) g ↔ ∀ j, g (h n b j) = K.input j (g (r n)) := by
  simp [Holds,D,eval,Kit.input]

theorem post (g : Env rank n) : Holds (C b K G) g ↔
    g (y n) = K.seq ((indices m).map fun e =>
      K.fork (K.fork (g (x b (G.src e))) (g (x b (G.dst e)))) (g (r n))) := by
  simp [Holds,C,eval,List.map_map,Function.comp_def]

def Answer := One (U n b) (D b K n) (C b K G)

def feed (n : Nat) (t : Tree rank) : Env rank n :=
  fun i => if lt : i.val - offset n b < 6 then K.input ⟨_,lt⟩ t else t

@[simp] theorem read_h (j : Fin 6) (t : Tree rank) :
    feed b K n t (h n b j) = K.input j t := by
  simp [feed,h,Nat.add_sub_cancel_left,j.isLt]

@[simp] theorem read_r (t : Tree rank) : feed b K n t (r n) = t := by
  have ne : ¬ (r n).val - offset n b < 6 := by unfold offset r; split <;> simp <;> omega
  exact dif_neg ne

theorem read_early {B : Terms rank n} (scope : Strategy (U n b) B)
    (θ : Env rank n) (j : Fin 6) : read B θ (h n b j) = θ (h n b j) := by
  rw [read,scope.1 _ (early b j).1,eval]

theorem read_late {B : Terms rank n} (scope : Strategy (U n b) B)
    (θ : Env rank n) : read B θ (r n) = θ (r n) := by
  rw [read,scope.1 _ (late b),eval]

theorem active {B : Terms rank n} (scope : Strategy (U n b) B) (t : Tree rank) :
    Holds (D b K n) (read B (feed b K n t)) := by
  apply (pre b K _).mpr
  intro j
  rw [read_early b scope,read_late b scope,read_h,read_r]

theorem sound (ans : Answer b K G) : G.Colourable := by
  obtain ⟨B,scope,_,relevant⟩ := (one_iff K.alphabet _ _ _).mp ans
  have access : K.Reads K.raw (feed b K n) (B (y n)) := by
    intro i here
    obtain ⟨univ,lt⟩ := scope.2 _ (y_output b) i here
    obtain ⟨j,rfl⟩ := before_y b i univ lt
    exact ⟨j,fun t => read_h b K j t⟩
  let value (v : Fin n) (t : Tree rank) := read B (feed b K n t) (x b v)
  let items (e : Fin m) (t : Tree rank) := K.fork (value (G.src e) t) (value (G.dst e) t)
  have output (t) : (B (y n)).eval (feed b K n t) = K.output items (indices m) t := by
    have ok := (post b K G _).mp (relevant _ (active b K scope t))
    rw [read_late b scope,read_r] at ok
    exact ok
  apply K.extract G (fun v => value v K.atom)
  intro e
  obtain ⟨j,eq⟩ := K.rigid access output e (mem_indices e)
  exact ⟨j,K.inj (eq K.atom)⟩

end JCA.Colouring.Six
