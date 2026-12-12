import JCA.Colouring.Two

namespace JCA.Colouring.Two
open Pattern
variable {S : Type} {rank : S → Nat} {k n : Nat} (K : Kit rank) (T : Family k)

def feed (k n : Nat) (t : Tree rank) : Env rank k n :=
  fun i => if i.val = 0 then blank K t else if i.val = 1 then block K t else t

@[simp] theorem read_lo (t : Tree rank) : feed K k n t (lo k n) = blank K t := rfl
@[simp] theorem read_hi (t : Tree rank) : feed K k n t (hi k n) = block K t := rfl
@[simp] theorem read_r (t : Tree rank) : feed K k n t (r k n) = t := by
  have a : (r k n).val ≠ 0 := by simp [r]
  have b : (r k n).val ≠ 1 := by simp [r]; omega
  rw [feed,if_neg a,if_neg b]

theorem copied {B : Terms rank k n} (scope : Strategy (U k n) B)
    (θ : Env rank k n) (i : Idx k n) (u : U k n i) : read B θ i = θ i := by
  rw [read,scope.1 _ u,eval]

theorem active {B : Terms rank k n} (scope : Strategy (U k n) B) (t : Tree rank) :
    Holds (D K k n) (read B (feed K k n t)) := by
  rw [pre,copied scope _ _ low,copied scope _ _ high,copied scope _ _ late,
    read_lo,read_hi,read_r]
  exact ⟨rfl,rfl⟩

theorem sound (answer : Answer K T) : Satisfiable T := by
  obtain ⟨B,scope,_,relevant⟩ := (one_iff K.alphabet _ _ _).mp answer
  let θ := feed K k T.length
  let value := fun v t => read B (θ t) (x T.length v)
  refine ⟨fun v => Three.bit (value v K.atom),?_⟩
  intro p mem
  obtain ⟨e,rfl⟩ := List.mem_iff_get.mp mem
  have access : Uses K θ (B (y k e)) := by
    intro i occ
    obtain ⟨u,lt⟩ := scope.2 _ (y_output e) i occ
    rcases before_y e u lt with rfl | rfl
    · exact .inl fun t => read_lo K t
    · exact .inr fun t => read_hi K t
  apply decode K (v := fun j => value (test T e j) K.atom)
  apply classify K (x := value (test T e 0)) (y := value (test T e 1))
    (z := value (test T e 2)) (q := fun t => read B (θ t) (tail k e)) access
  intro t
  have eq := (post K T _).mp (relevant _ (active K scope t)) e
  rw [copied scope _ _ late,read_r] at eq
  exact eq

instance (k n : Nat) (i : Idx k n) : Decidable (U k n i) := by unfold U; infer_instance

variable (a : Fin k → Bool)

def shift (e : Fin T.length) := offset (Three.choose a (test T e))

def strategy : Terms rank k T.length :=
  fun i =>
    if U k T.length i then hole i
    else if hv : i.val - 2 < k then lift (Three.truth K (a ⟨_,hv⟩))
    else if left : i.val - (2+k) < T.length then
      pad K.pair (hole (lo k T.length)) (shift T a ⟨_,left⟩) (hole (hi k T.length))
    else if right : i.val - (2+k+T.length) < T.length then
      pad K.pair (hole (lo k T.length)) (shift T a ⟨_,right⟩) (lift K.atom)
    else lift K.atom

theorem scope : Strategy (U k T.length) (strategy K T a) := by
  constructor
  · intro i u; exact if_pos u
  · intro j out i occ
    have two : 2 ≤ j.val := Nat.le_of_not_gt (fun h => out (.inl h))
    have l : U k T.length (lo k T.length) ∧ lo k T.length < j :=
      ⟨low,by simp only [lo,Fin.lt_def]; omega⟩
    have h : U k T.length (hi k T.length) ∧ hi k T.length < j :=
      ⟨high,by simp only [hi,Fin.lt_def]; omega⟩
    rw [strategy,if_neg out] at occ
    split at occ
    · exact (no_lift _ _ occ).elim
    · split at occ
      · rcases pad_scope K _ _ _ occ with eq | eq
        · cases (show i = lo k T.length from eq); exact l
        · cases (show i = hi k T.length from eq); exact h
      · split at occ
        · rcases pad_scope K _ _ _ occ with eq | no
          · cases (show i = lo k T.length from eq); exact l
          · exact (no_lift _ _ no).elim
        · exact (no_lift _ _ occ).elim

theorem at_x (v : Fin k) : strategy K T a (x T.length v) = lift (Three.truth K (a v)) := by
  rw [strategy,if_neg (x_output v)]
  simp [x,Nat.add_sub_cancel_left,v.isLt]

theorem at_y (e : Fin T.length) : strategy K T a (y k e) =
    pad K.pair (hole (lo k T.length)) (shift T a e) (hole (hi k T.length)) := by
  have ge : ¬ (y k e).val - 2 < k := by simp only [y]; omega
  rw [strategy,if_neg (y_output e),dif_neg ge]
  simp [y,Nat.add_sub_cancel_left,e.isLt]

theorem at_tail (e : Fin T.length) : strategy K T a (tail k e) =
    pad K.pair (hole (lo k T.length)) (shift T a e) (lift K.atom) := by
  have ge : ¬ (tail k e).val - 2 < k := by simp only [tail]; omega
  have right : ¬ (tail k e).val - (2+k) < T.length := by simp only [tail]; omega
  rw [strategy,if_neg (tail_output e),dif_neg ge,dif_neg right]
  simp [tail,Nat.add_sub_cancel_left,e.isLt]

theorem complete (sat : Satisfiable T) : Answer K T := by
  obtain ⟨values,ok⟩ := sat
  have s := scope K T values
  refine (one_iff K.alphabet _ _ _).mpr ⟨_,s,⟨_,active K s K.atom⟩,?_⟩
  intro θ prem
  obtain ⟨l,h⟩ := (pre K _).mp prem
  rw [copied s _ _ low, copied s _ _ late] at l
  rw [copied s _ _ high, copied s _ _ late] at h
  apply (post K T _).mpr
  intro e
  have chosen := Three.choose_ok (p := test T e) (ok _ (T.get_mem e))
  rw [copied s _ _ late]
  simp only [read,at_x,at_y,at_tail,pad_eval,eval,eval_lift,l,h,chosen,shift]
  exact align K _ _

theorem satisfiable : Answer K T ↔ Satisfiable T := ⟨sound K T,complete K T⟩

/-- One fixed input equation and a single conclusion equation.
    Exactly two inputs come before the outputs. Only r follows them. -/
theorem reduction {m : Nat} (G : Graph n m) :
    Answer K (Triples.tests G) ↔ G.Colourable :=
  (satisfiable K _).trans (Triples.reduction G)

end JCA.Colouring.Two
