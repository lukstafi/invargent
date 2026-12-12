import JCA.Maximal.BitSamples

namespace JCA.Maximal.Samples
open Certificate

variable {m k : Nat} {X : Type}

def words (m k : Nat) : List (Fin k → Fin m) := Decision.tuples k (fun _ => names m)

theorem all_words (w : Fin k → Fin m) : w ∈ words m k :=
  (Decision.mem_tuples ..).mpr fun _ => mem_names _

theorem names_nodup (m) : (names m).Nodup := by
  unfold names
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt
  rw [List.getElem_ofFn,List.getElem_ofFn]
  exact fun eq => Nat.ne_of_lt lt (congrArg Fin.val eq)

theorem words_nodup (m k) : (words m k).Nodup := by
  induction k with
  | zero => simp [words,Decision.tuples]
  | succ k ih =>
    rw [words,Decision.tuples]
    apply List.pairwise_flatMap.mpr
    constructor
    · intro _ _
      apply List.pairwise_map.mpr
      exact List.Pairwise.imp (fun {_ _} ne eq => ne
        (funext fun i => congrFun eq i.succ)) ih
    · apply List.Pairwise.imp _ (names_nodup m)
      intro x y ne l hl r hr eq
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hl
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hr
      exact ne (congrFun eq 0)

theorem flatMap_length {Y : Type} (xs : List X) (f : X → List Y) (k : Nat)
    (constant : ∀ x, (f x).length = k) : (xs.flatMap f).length = xs.length * k := by
  induction xs with
  | nil => simp
  | cons x xs h =>
    rw [List.flatMap_cons,List.length_append,constant,h,List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem words_length (m k) : (words m k).length = m ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [words,Decision.tuples,Nat.pow_succ,← ih,Nat.mul_comm]
    rw [flatMap_length _ _ (words m k).length (by intro; rw [List.length_map]; rfl)]
    simp [names]

def flat (w : Fin k → Fin m) := decide (∀ i j, w i = w j)
def available (m k : Nat) := (words m k).filter fun w => !(flat w)

theorem available_iff [Nonempty (Fin k)] (w : Fin k → Fin m) :
    w ∈ available m k ↔ ∀ a, ∃ i, w i ≠ a := by
  simp only [available,List.mem_filter,all_words,true_and,flat,Bool.not_eq_true',
    decide_eq_false_iff_not]
  constructor
  · intro no a
    apply Classical.byContradiction
    intro miss
    have same i : w i = a := Classical.byContradiction fun ne => miss ⟨i,ne⟩
    exact no fun i j => (same i).trans (same j).symm
  · intro varies same
    obtain ⟨i,ne⟩ := varies (w (Classical.choice (inferInstance : Nonempty (Fin k))))
    exact ne (same i _)

theorem flat_length (m k) [Nonempty (Fin k)] :
    ((words m k).filter flat).length = m := by
  classical
  obtain ⟨i⟩ := ‹Nonempty (Fin k)›
  let consts := (names m).map (fun x (_ : Fin k) => x)
  have nd : consts.Nodup :=
    List.pairwise_map.mpr (List.Pairwise.imp
      (fun {_ _} ne e => ne (congrFun e i)) (names_nodup m))
  have same (w) : w ∈ consts ↔ w ∈ (words m k).filter flat := by
    rw [List.mem_filter,flat,decide_eq_true_eq]
    constructor
    · intro h
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
      exact ⟨all_words _,fun _ _ => rfl⟩
    · rintro ⟨_,eq⟩
      exact List.mem_map.mpr ⟨w i,mem_names _,funext (eq i)⟩
  have sized : ((words m k).filter flat).length = consts.length :=
    Nat.le_antisymm
      (Thesis.Tuples.length_bound ((words_nodup m k).filter _) (fun _ => (same _).mpr))
      (Thesis.Tuples.length_bound nd (fun _ => (same _).mp))
  simpa [consts,names] using sized

theorem split_count (xs : List X) (p : X → Bool) :
    (xs.filter (!p ·)).length + (xs.filter p).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases e : p x <;> simp [e] <;> omega

theorem capacity (m k) [Nonempty (Fin k)] :
    (available m k).length + m = m ^ k := by
  rw [available,← words_length]
  exact (congrArg (fun v => ((words m k).filter (!flat ·)).length + v)
    (flat_length m k).symm).trans (split_count _ _)

end JCA.Maximal.Samples
