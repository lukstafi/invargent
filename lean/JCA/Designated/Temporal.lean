import JCA.Designated.Cells

namespace JCA.Designated.Tracks
open Raw

variable {S B : Type} {rank : S → Nat}
    {R : Bool → Rules rank} {goal : B → Shade → Raw rank B}
    {b : B} {p : Bool} {x : Tree rank}

abbrev Row (rank : S → Nat) (B : Type) := Index → Raw rank B

def Horizontal (R : Bool → Rules rank) (goal : B → Shade → Raw rank B) (z : Row rank B) :=
  ∀ i, Near R goal (z i) (z (inc i))

def Vertical (R : Bool → Rules rank) (goal : B → Shade → Raw rank B)
    (p : Bool) (b : B) (x : Tree rank) (z : Row rank B) :=
  ∀ i j, Near R goal (cons b (prev p i j) x (z (prev p i j).2)) (z i)

def Checks (R : Bool → Rules rank) (goal : B → Shade → Raw rank B)
    (p : Bool) (b : B) (x : Tree rank) :=
  ∃ z, Horizontal R goal z ∧ Vertical R goal p b x z

theorem propagate (P : Index → Prop) (start : P 0) (along : ∀ i, P i → P (inc i)) :
    ∀ i, P i := by
  have all (k : Nat) (h : k < 17) : P ⟨k,h⟩ := by
    induction k with
    | zero => exact start
    | succ k ih =>
      have lt : k < 17 := by omega
      have eq : inc ⟨k,lt⟩ = ⟨k+1,h⟩ := by
        exact Fin.ext (Nat.mod_eq_of_lt h)
      rw [← eq]
      exact along _ (ih lt)
  exact fun i => all _ i.isLt

def lastRow (p : Bool) (b : B) : Row rank B := fun i => stop b (p,i)

def push (p : Bool) (b : B) (x : Tree rank) (z : Row rank B) : Row rank B :=
  fun i => cons b (p,i) x (z i)

theorem whole {z : Row rank B} (h : Horizontal R goal z) (v : Vertical R goal p b x z) :
    z = lastRow p b ∨ ∃ y w, z = push p b y w := by
  have shapeZ (i) := shape (s := fun j => z (prev p i j).2) (v i)
  have link (i) := sync (shapeZ i) (shapeZ (inc i)) (h i)
  have first : z 0 = stop b (p,0) ∨ ∃ y t, z 0 = cons b (p,0) y t := by
    generalize e : z 0 = t
    have m := shapeZ 0
    rw [e] at m
    cases m with
    | endOf => exact .inl rfl
    | item => exact .inr ⟨_,_,rfl⟩
  rcases first with e | ⟨y,t,e⟩
  · exact .inl (funext (propagate (fun i => z i = stop b (p,i)) e fun i => (link i).1))
  · have nextRow := propagate (fun i => ∃ s, z i = cons b (p,i) y s) ⟨t,e⟩
      (fun i ⟨w,eq⟩ => (link i).2 y w eq)
    exact .inr ⟨y,fun i => (nextRow i).choose,funext fun i => (nextRow i).choose_spec⟩

def length : Raw rank B → Nat
  | .cell _ _ _ t => length t + 1
  | _ => 0

theorem recover_row {x : Tree rank} {z : Row rank B} (h : Horizontal R goal z) (v : Vertical R goal p b x z) :
    ∃ y, Reach (R p) x y ∧ ∀ i, goal b (p,i) = paint (p,i) y := by
  rcases whole h v with rfl | ⟨y,w,rfl⟩
  · refine ⟨x,.done _,?_⟩
    intro j
    obtain ⟨i,eq⟩ := exhaust p j
    have atEnd : goal b (prev p i 0) = paint (prev p i 0) x := (split_cons (v i 0)).2.2.1
    rwa [← eq]
  · have h' : Horizontal R goal w := fun i => (split_cons (h i)).2.2.2
    have v' : Vertical R goal p b y w := fun i j => (split_cons (v i j)).2.2.2
    have s := (read (c := prev p 0 0) (d := (p,0)) (x := x) (y := y)
      (split_cons (v 0 0)).2.2.1 (forward p 0 0)).1
    obtain ⟨u,run,eq⟩ := recover_row h' v'
    exact ⟨u,.next s run,eq⟩
termination_by length (z 0)
decreasing_by
  subst_vars
  exact Nat.lt_succ_self _

theorem supply {y} (run : Reach (R p) x y) (endpoints : ∀ i, goal b (p,i) = paint (p,i) y) :
    Checks R goal p b x := by
  induction run with
  | done x =>
    refine ⟨lastRow p b,fun i => .endAt (horizontal ..),?_⟩
    intro i j
    have e : finish goal b (prev p i j) =
        cons b (prev p i j) x (lastRow p b (prev p i j).2) := by
      simp only [finish,cons,prev,fromTrack,endpoints,lastRow]
    rw [← e]
    exact .last (directed ..)
  | @next x y z first _ ih =>
    obtain ⟨w,h,v⟩ := ih endpoints
    exact ⟨push p b y w,fun i =>
      .byCell (.shade (horizontal ..)) (across (horizontal ..) _) (h i),
      fun i j => .byCell (.shade (step_adj (directed ..))) (advance (directed ..) first) (v i j)⟩

theorem temporal :
    Checks R goal p b x ↔ ∃ y, Reach (R p) x y ∧ ∀ i, goal b (p,i) = paint (p,i) y :=
  ⟨fun ⟨_,h,v⟩ => recover_row h v,fun ⟨_,run,endpoints⟩ => supply run endpoints⟩

end JCA.Designated.Tracks
