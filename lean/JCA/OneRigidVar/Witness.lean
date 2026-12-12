import JCA.OneRigidVar.Counter

/- Synchronize the bit tests by sharing one variable. Every solution
   contains an exponentially long right spine and therefore retains
   exponentially many distinct subtrees even with maximal sharing. -/
namespace JCA.OneRigidVar.Counter
open Chains TreeTest Marks

def spine : T → List Nat
  | .leaf _ => []
  | .fork l r => depth l :: spine r

def encode : List Nat → T
  | [] => .leaf ()
  | j :: w => .fork (numeral j) (encode w)

theorem spine_encode (w : List Nat) : spine (encode w) = w := by
  induction w with
  | nil => rfl
  | cons j w ih => rw [encode,spine,depth_numeral,ih]

def flags : Binary.Cover (Option Bool) where
  items := [none,some false,some true]
  complete
    | none => by simp
    | some b => by cases b <;> simp

variable {n : Nat}

def machine (i : Fin n) : Machine Unit (Fin (n+1) × Option Bool) where
  constants := unit
  states := product (indices (n+1)) flags
  leaf _ := (clip n 0,some false)
  fork a b := (clip n (a.1.val+1),step i.val a.1.val b.2)

theorem counter_depth (i : Fin n) (t : T) :
    ((machine i).eval t).1.val = min (depth t) n := by
  induction t with
  | leaf => rfl
  | fork l r ih _ =>
    change min (((machine i).eval l).1.val+1) n = min (depth l + 1) n
    rw [ih]
    omega

theorem result (i : Fin n) (t : T) : ((machine i).eval t).2 = run i.val (spine t) := by
  induction t with
  | leaf => rfl
  | fork l r _ ih =>
    change step i.val ((machine i).eval l).1.val ((machine i).eval r).2 = _
    rw [counter_depth,ih,spine,run]
    simp only [step,show min (depth l) n < i.val ↔ depth l < i.val by omega,
      show min (depth l) n = i.val ↔ depth l = i.val by omega,
      show i.val < min (depth l) n ↔ i.val < depth l by omega]

def accept (s : Fin (n+1) × Option Bool) := decide (s.2 = some true)

def goalAt (i : Fin n) := Anchor.equation (machine i) () accept x

def problem (n : Nat) := Goal.system (indices n) unit unit () goalAt

theorem goalAt_iff (i : Fin n) (d : Unit → T) :
    (goalAt i).Holds d ↔ run i.val (spine (d ())) = some true := by
  rw [goalAt,Anchor.equation_iff,accept,decide_eq_true_eq,result]
  rfl

theorem problem_iff (n : Nat) (d : Unit → T) :
    (problem n).Solves d ↔ Valid n (spine (d ())) :=
  ⟨fun h i => (goalAt_iff i d).mp (h i),fun h i => (goalAt_iff i d).mpr (h i)⟩

def witness (n : Nat) := encode (word n)

theorem positive (n : Nat) : (problem n).Solves (fun _ => witness n) := by
  rw [problem_iff,witness,spine_encode]
  exact valid n

theorem exact_length (n : Nat) : (spine (witness n)).length + 1 = 2^n := by
  rw [witness,spine_encode,length_word]

theorem lower_length {d : Unit → T} (h : (problem n).Solves d) :
    2^n ≤ (spine (d ())).length + 1 :=
  length_lower ((problem_iff n d).mp h)

theorem nodes {xs : List T} (closed : ClosedList xs) {t : T} (m : t ∈ xs) :
    (spine t).length + 1 ≤ xs.length := by
  let count (k : Nat) := (xs.filter (fun x => decide ((spine x).length ≤ k))).length
  have aux : (spine t).length + 1 ≤ count (spine t).length := by
    induction t with
    | leaf c =>
      exact List.length_pos_of_mem (List.mem_filter.mpr ⟨m,decide_eq_true (Nat.le_refl _)⟩)
    | fork l r _ ih =>
      let k := (spine r).length
      let ys := xs.filter fun x => decide ((spine x).length ≤ k+1)
      let f := fun x => decide ((spine x).length ≤ k)
      have pos : 0 < (ys.filter fun x => !f x).length := by
        apply List.length_pos_of_mem (a := Data.fork l r)
        simp [List.mem_filter,ys,f,k,spine,m]
      have partition := (List.filter_append_perm f ys).length_eq
      rw [List.length_append] at partition
      have e : (ys.filter f).length = count k := by
        unfold ys count f
        rw [List.filter_filter]
        have eq : (fun x => decide ((spine x).length ≤ k) && decide ((spine x).length ≤ k+1)) =
            (fun x => decide ((spine x).length ≤ k)) := by
          funext x
          apply Bool.eq_iff_iff.mpr
          simp only [Bool.and_eq_true,decide_eq_true_eq]
          omega
        rw [eq]
      have h : k+1 ≤ count k := ih (closed _ _ m).2
      change k+1+1 ≤ ys.length
      omega
  exact Nat.le_trans aux (List.length_filter_le _ _)

theorem lower_shared {d : Unit → T} (h : (problem n).Solves d)
    {xs : List T} (closed : ClosedList xs) (m : d () ∈ xs) : 2^n ≤ xs.length :=
  Nat.le_trans (lower_length h) (nodes closed m)

theorem states (i : Fin n) : (machine i).states.items.length = (n+1)*3 := by
  change (product (indices (n+1)) flags).items.length = _
  rw [length_product]
  simp [indices,flags]

def width (n : Nat) := Anchor.width ((n+1)*3) 1 1

def certificate (i : Fin n) : (goalAt i).Input (width n) := by
  have b := Anchor.input (machine i) () accept x
  rw [states] at b
  exact b

def size (n : Nat) := n * width n + width n + n + 1 + 1

def input (n : Nat) : (problem n).Input (size n) := by
  have b := Goal.bundle (indices n) unit unit () goalAt certificate
    (width n) (fun _ => Nat.le_refl _)
  have eq : Goal.size (indices n) unit unit (width n) = size n := by
    simp [Goal.size,indices,unit,size]
  rw [eq] at b
  exact b

/-- The language of a replacement need only be a nonempty subset
    of the original language for the same lower bound to apply. -/
theorem refinement {I : Type} (P : System I Unit Unit) {k : Nat} (B : P.Input k)
    (sat : ∃ d, P.Solves d) (sound : ∀ d, P.Solves d → (problem n).Solves d) :
    2^n ≤ (2*k+1)^P.goals.items.length := by
  obtain ⟨t,h⟩ := Option.isSome_iff_exists.mp ((solve_iff P).mpr sat)
  obtain ⟨xs,c,m,len⟩ := solve_shared P B h
  exact Nat.le_trans (lower_shared (sound _ (solve_sound P h)) c m) len

theorem goal_refinement (G : Goal Unit Unit) {k : Nat} (B : G.Input k)
    (sat : ∃ d, G.Holds d) (sound : ∀ d, G.Holds d → (problem n).Solves d) :
    2^n ≤ 2*k+1 := by
  let L := goal unit () G.rules G.lhs G.rhs
  have spec (t : T) : L.accepts t ↔ G.Holds (fun _ => t) := goal_iff ..
  obtain ⟨d,h⟩ := sat
  obtain ⟨t,e⟩ := Option.isSome_iff_exists.mp
    (L.choose_iff.mpr ⟨d (),(spec _).mpr h⟩)
  obtain ⟨xs,c,m,len⟩ := L.chosen_bound (goal_covered B unit ()) e
  exact Nat.le_trans (lower_shared (sound _ ((spec t).mp (L.chosen e).1)) c m) len

end JCA.OneRigidVar.Counter
