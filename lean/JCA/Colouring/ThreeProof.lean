import JCA.Colouring.Three

namespace JCA.Colouring.Three
open Pattern
variable {S : Type} {rank : S → Nat} {k : Nat} (K : Kit rank) (T : Family k)

def feed (k : Nat) (t : Tree rank) : Env rank k :=
  fun i => if lt : i.val < 3 then K.fork (label K ⟨_,lt⟩) t else t

@[simp] theorem read_h (j : Fin 3) (t : Tree rank) :
    feed K k t (h k j) = K.fork (label K j) t := dif_pos j.isLt

@[simp] theorem read_r (t : Tree rank) : feed K k t (r k) = t := by
  exact dif_neg (show ¬ (r k).val < 3 by simp [r])

theorem read_early {B : Terms rank k} (scope : Strategy (U k) B)
    (θ : Env rank k) (j : Fin 3) : read B θ (h k j) = θ (h k j) := by
  rw [read,scope.1 _ (early j).1,eval]

theorem read_late {B : Terms rank k} (scope : Strategy (U k) B)
    (θ : Env rank k) : read B θ (r k) = θ (r k) := by
  rw [read,scope.1 _ late,eval]

theorem active {B : Terms rank k} (scope : Strategy (U k) B) (t : Tree rank) :
    Holds (D K k) (read B (feed K k t)) := by
  apply (pre K _).mpr
  intro j
  rw [read_early scope,read_late scope,read_h,read_r]

theorem sound (ans : Answer K T) : Satisfiable T := by
  obtain ⟨B,scope,_,relevant⟩ := (one_iff K.alphabet _ _ _).mp ans
  have access : K.Reads (label K) (feed K k) (B (y k)) := by
    intro i here
    obtain ⟨univ,lt⟩ := scope.2 _ y_output i here
    obtain ⟨j,rfl⟩ := before_y univ lt
    exact ⟨j,fun t => read_h K j t⟩
  let value (v : Fin k) (t : Tree rank) := read B (feed K k t) (x v)
  let items (p : Test k) (t : Tree rank) := triple K (fun i => value (p i) t)
  have outputs (t) : (B (y k)).eval (feed K k t) = K.output items T t := by
    have ok := (post K T _).mp (relevant _ (active K scope t))
    rw [read_late scope,read_r] at ok
    exact ok
  refine ⟨fun v => bit (value v K.atom),?_⟩
  intro p mem
  obtain ⟨j,eq⟩ := K.rigid access outputs p mem
  refine ⟨j,fun i => ?_⟩
  have colour : value (p i) K.atom = truth K (decide (i = j)) :=
    congrFun (triple_inj K (eq K.atom)) i
  dsimp only
  rw [colour,invert]

def choose (a : Fin k → Bool) (p : Test k) : Fin 3 :=
  if a (p 0) then 0 else if a (p 1) then 1 else 2

theorem choose_ok {a : Fin k → Bool} {p : Test k}
    (ok : exactlyOne (fun i => a (p i))) : ∀ i, a (p i) = decide (i = choose a p) := by
  obtain ⟨j,all⟩ := ok
  have eq : choose a p = j := by
    rcases Kit.cases3 j with rfl | rfl | rfl <;> simp [choose,all]
  rw [eq]; exact all

def body (a : Fin k → Bool) : Pattern rank (Idx k) :=
  K.pack (T.map fun p => hole (h k (choose a p)))

instance (k : Nat) (i : Idx k) : Decidable (U k i) := by unfold U; infer_instance

def strategy (a : Fin k → Bool) : Terms rank k :=
  fun i =>
    if U k i then hole i
    else if i = y k then body K T a
    else if lt : i.val - 3 < k then lift (truth K (a ⟨_,lt⟩))
    else lift K.atom

theorem scope (a : Fin k → Bool) : Strategy (U k) (strategy K T a) := by
  constructor
  · intro i hi; exact if_pos hi
  · intro j out i occ
    rw [strategy,if_neg out] at occ
    split at occ
    · rename_i eq
      subst j
      obtain ⟨t,mem,o⟩ := (K.occurs_pack _ _).mp occ
      obtain ⟨p,_,rfl⟩ := List.mem_map.mp mem
      cases (show i = h k (choose a p) from o)
      exact early _
    · split at occ <;> exact (no_lift _ _ occ).elim

@[simp] theorem at_x (a : Fin k → Bool) (v : Fin k) :
    strategy K T a (x v) = lift (truth K (a v)) := by
  have ne : x v ≠ y k := by simp [x,y,Fin.ext_iff]; omega
  rw [strategy,if_neg (output v),if_neg ne]
  simp [x,Nat.add_sub_cancel_left,v.isLt]

@[simp] theorem at_y (a : Fin k → Bool) : strategy K T a (y k) = body K T a := by
  rw [strategy,if_neg y_output,if_pos rfl]

theorem complete (sat : Satisfiable T) : Answer K T := by
  obtain ⟨a,ok⟩ := sat
  have s := scope K T a
  refine (one_iff K.alphabet _ _ _).mpr ⟨_,s,⟨_,active K s K.atom⟩,?_⟩
  intro θ premise
  have values := (pre K _).mp premise
  apply (post K T _).mpr
  have expr : read (strategy K T a) θ (y k) =
      K.seq (T.map (fun p => θ (h k (choose a p)))) := by
    simp [read,body,eval,Function.comp_def]
  rw [expr]
  congr 1
  apply List.map_congr_left
  intro p mem
  rw [← read_early s θ,values]
  simp only [label,read,at_x,eval_lift,choose_ok (ok _ mem)]

theorem satisfiable : Answer K T ↔ Satisfiable T := ⟨sound K T,complete K T⟩

/-- Sharpening of prop:colouring (2). Only three early inputs and a
    single fixed input equality are needed, with one final universal. -/
theorem reduction {n m : Nat} (G : Graph n m) :
    Answer K (Triples.tests G) ↔ G.Colourable :=
  (satisfiable K _).trans (Triples.reduction G)

end JCA.Colouring.Three
