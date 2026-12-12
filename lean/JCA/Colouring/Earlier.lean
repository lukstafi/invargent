import JCA.Colouring.SixForward

namespace JCA.Colouring.Six.Earlier
open Pattern
variable {S : Type} {rank : S → Nat} {n m : Nat}
variable (K : Kit rank) (G : Graph n m)

/-- Interchange the last two moves. Vertex outputs still precede r,
    but the output list can now read r directly. -/
def swap (i : Idx n) := if i = y n then r n else if i = r n then y n else i

def U (n : Nat) (i : Idx n) := Six.U n false (swap i)

def D (n : Nat) := (Six.D false K n).map (Eqn.map (fun i => hole (swap i)))
def C := (Six.C false K G).map (Eqn.map (fun i => hole (swap i)))

def Answer := One (U n) (D K n) (C K G)

@[simp] theorem swap_y : swap (y n) = r n := if_pos rfl
@[simp] theorem swap_r : swap (r n) = y n := by simp [swap,y,r]
@[simp] theorem swap_x (v : Fin n) : swap (x false v) = x false v := by
  have ne : x false v ≠ r n := by simp [x,r,Fin.ext_iff]; omega
  rw [swap,if_neg (x_ne_y false v),if_neg ne]

@[simp] theorem swap_h (j : Fin 6) : swap (h n false j) = h n false j := by
  have a : h n false j ≠ y n := by simp [h,y,offset,Fin.ext_iff]; omega
  have b : h n false j ≠ r n := by simp [h,r,offset,Fin.ext_iff]; omega
  rw [swap,if_neg a,if_neg b]

theorem swap_twice (i : Idx n) : swap (swap i) = i := by
  by_cases y : i = y n
  · rw [y,swap_y,swap_r]
  by_cases r : i = r n
  · rw [r,swap_r,swap_y]
  simp only [swap,if_neg y,if_neg r]

theorem input_only (eq : Eqn rank (Idx n)) (mem : eq ∈ D K n) (i : Idx n)
    (occ : occurs i eq.lhs ∨ occurs i eq.rhs) : U n i := by
  obtain ⟨e,mh,rfl⟩ := List.mem_map.mp mem
  simp only [Eqn.map,occurs_sub,occurs] at occ
  unfold U
  apply Six.input_only false K e mh
  rcases occ with ⟨j,h,rfl⟩ | ⟨j,h,rfl⟩
  · rw [swap_twice]; exact .inl h
  · rw [swap_twice]; exact .inr h

instance (n : Nat) (i : Idx n) : Decidable (U n i) := by unfold U; infer_instance

theorem output : ¬ U n (r n) := by rw [U,swap_r]; exact y_output false

theorem tail_input : U n (y n) := by rw [U,swap_y]; exact late false

theorem vertex (v : Fin n) : ¬ U n (x false v) := by
  rw [U,swap_x]; exact vertex_output false v

def body (n m : Nat) : Pattern rank (Idx n) :=
  K.pack ((indices m).map fun _ => K.pair (lift K.two) (hole (y n)))

def strategy (n m : Nat) : Terms rank n :=
  fun i => if U n i then hole i
    else if i = r n then body K n m
    else lift K.atom

theorem scope (n m : Nat) : Strategy (U n) (strategy K n m) := by
  constructor
  · intro i hi
    exact if_pos hi
  · intro j out i occ
    rw [strategy,if_neg out] at occ
    split at occ
    · rename_i eq
      subst j
      obtain ⟨p,mem,o⟩ := (K.occurs_pack _ _).mp occ
      obtain ⟨e,_,rfl⟩ := List.mem_map.mp mem
      simp only [K.occurs_pair,no_lift,occurs,false_or] at o
      subst i
      exact ⟨tail_input,by simp [y,r,Fin.lt_def]⟩
    · exact (no_lift _ _ occ).elim

@[simp] theorem at_vertex (v : Fin n) : strategy K n m (x false v) = lift K.atom := by
  have ne : x false v ≠ r n := by simp [x,r,Fin.ext_iff]; omega
  rw [strategy,if_neg (vertex v),if_neg ne]

theorem always (θ : Env rank n) : Holds (C K G) (read (strategy K n m) θ) := by
  have answer : strategy K n m (r n) = body K n m := by rw [strategy,if_neg output,if_pos rfl]
  have last : strategy K n m (y n) = hole (y n) := if_pos tail_input
  rw [C,holds_map,post]
  simp only [eval,swap_y,swap_r,swap_x,read,answer,body,Kit.eval_pack,
    List.map_map,Function.comp_def,Kit.eval_pair,eval_lift,last,at_vertex]
  rfl

/-- Allowing the list to use r makes this variant accept every graph. -/
theorem universal : Answer K G := by
  refine (one_iff K.alphabet _ _ _).mpr ⟨_,scope K n m,?_,fun θ _ => always K G θ⟩
  let θ : Env rank n := fun i => feed false K n K.atom (swap i)
  refine ⟨θ,?_⟩
  rw [D,holds_map,pre]
  intro j
  have first : U n (h n false j) := by rw [U,swap_h]; exact (early false j).1
  have s := scope K n m
  simp only [eval,swap_h,swap_r,read,s.1 _ first,s.1 _ tail_input,θ,swap_y,read_r,read_h]

end JCA.Colouring.Six.Earlier
