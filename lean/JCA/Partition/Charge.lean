import JCA.Partition.Count

namespace JCA.Partition
open Pattern

variable {S X : Type} {rank : S → Nat}

/-- Every symbol has at most one child. -/
def Monadic (rank : S → Nat) := ∀ g, rank g ≤ 1

theorem Monadic.one (mono : Monadic rank) {g : S} (i j : Fin (rank g)) :
    i = j := by have := mono g; omega

theorem Monadic.unique (mono : Monadic rank) {p : Pattern rank X} {x y : X}
    (left : occurs x p) (right : occurs y p) : x = y := by
  induction p with
  | hole z => exact Eq.trans (show x = z from left) (Eq.symm right)
  | node g args ih =>
    obtain ⟨i,hi⟩ := left
    obtain ⟨j,hj⟩ := right
    have eq := mono.one i j
    subst i
    exact ih _ hi hj

/-- Upward labels let us count all equations at once, or only equations
    whose final left side contains a specified representative. -/
def Upward (P : Pattern rank X → Prop) :=
  ∀ {g : S} {args : Fin (rank g) → Pattern rank X} (i : Fin (rank g)),
    P (args i) → P (node g args)

variable {a : Pivot rank X} {p q : Pattern rank X} {P : Pattern rank X → Prop}
    {μ : X → Pattern rank X} {D : Constraint rank X} {ps : List (Pivot rank X)}

theorem differs {ds x u} (w : Walk p q ds x u) : p ≠ q := by
  induction w with
  | left _ _ h => exact h
  | right _ _ h => exact Ne.symm h
  | down i _ ih => exact fun eq => ih (congrFun (eq_of_heq (Pattern.node.inj eq).2) i)

/-- One pivot makes its whole equation identical, since the path has no
    siblings on either side. -/
theorem closes (mono : Monadic rank) (w : Walk p q a.path a.var a.term)
    (absent : ¬ occurs a.var a.term) : p.sub a.bind = q.sub a.bind := by
  have terminal : (hole a.var).sub a.bind = a.term.sub a.bind := by
    rw [sub,Pivot.bind,if_pos rfl]
    symm
    apply Eq.trans _ (sub_id _)
    apply congr_sub
    intro y occ
    have ne : y ≠ a.var := fun h => absent (h ▸ occ)
    exact if_neg ne
  suffices ∀ {p q : Pattern rank X} {ds x u}, Walk p q ds x u →
      (hole x).sub a.bind = u.sub a.bind → p.sub a.bind = q.sub a.bind from
    this w terminal
  intro p q ds x u walk eq
  induction walk with
  | left => exact eq
  | right => exact eq.symm
  | down i _ ih =>
    rw [sub,sub]
    congr 1
    funext j
    rw [mono.one j i]
    exact ih eq

theorem label {ds x u} (w : Walk p q ds x u) (up : Upward P)
    (eq : p.sub μ = q.sub μ) (hit : P (μ x)) : P (p.sub μ) := by
  induction w with
  | left => exact hit
  | right => rw [eq]; exact hit
  | down i _ ih =>
    exact up i (ih (congrFun (eq_of_heq (Pattern.node.inj eq).2) i) hit)

def pending (P : Pattern rank X → Prop) (μ : X → Pattern rank X) (e : Eqn rank X) :=
  e.lhs ≠ e.rhs ∧ P (e.lhs.sub μ)

theorem credit (mono : Monadic rank) (base : Tree rank) (up : Upward P)
    (u : Unifies D μ) (run : Run D ps) :
    count (ps.map Pivot.var) (fun x => P (μ x)) ≤ count D (pending P μ) := by
  induction run with
  | done => exact Nat.zero_le _
  | @step D a ps found rest ih =>
    have comp := Pivot.compatible found u
    have now : Unifies (D.map (Eqn.map a.bind)) μ := by
      rwa [unifies_map,comp]
    have tail := ih now
    rw [count_map D] at tail
    let later := fun e : Eqn rank X => pending P μ (e.map a.bind)
    have imp (e : Eqn rank X) (_ : e ∈ D) (h : later e) : pending P μ e := by
      simp only [later,pending,Eqn.map,sub_sub,comp] at h
      exact ⟨fun same => h.1 (congrArg _ same),h.2⟩
    rw [List.map_cons,count_cons]
    split
    · rename_i hit
      obtain ⟨e,mem,w⟩ := found
      have absent := Walk.absent w (u.instances (fun _ => base) e mem)
      have gone : ¬ later e := fun h => h.1 (closes mono w absent)
      have initial : pending P μ e := ⟨differs w,label w up (u e mem) hit⟩
      have lt := count_more imp mem gone initial
      exact Nat.le_trans (Nat.le_of_eq (Nat.add_comm _ _))
        (Nat.lt_of_le_of_lt tail lt)
    · rw [Nat.zero_add]
      exact Nat.le_trans tail (count_mono imp)

theorem unchanged (x : X) (miss : x ∉ ps.map Pivot.var) : compose ps x = hole x := by
  induction ps with
  | nil => rfl
  | cons a ps ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at miss
    change (a.bind x).sub (compose ps) = _
    rw [Pivot.bind,if_neg miss.1,sub,ih miss.2]

/-- A list of distinct, changed variables with the specified label
    costs at least that many initially nontrivial equations of the same
    label. The proof does not presume that a given unifier was minimal. -/
theorem charge (mono : Monadic rank) (base : Tree rank) (up : Upward P)
    (run : Run D ps) {xs : List X} (distinct : xs.Nodup)
    (changed : ∀ x ∈ xs, compose ps x ≠ hole x)
    (hit : ∀ x ∈ xs, P (compose ps x)) :
    xs.length ≤ count D (pending P (compose ps)) := by
  apply Nat.le_trans _ (credit mono base up run.unifies run)
  apply length_le_count distinct
  intro x mem
  exact ⟨Classical.byContradiction fun h => changed x mem (unchanged x h),hit x mem⟩

end JCA.Partition
