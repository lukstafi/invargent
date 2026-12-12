import JCA.Decision.Inputs
import JCA.Decision.Syntax

namespace JCA.Decision.Syntax
open Certificate

variable {m n : Nat} {rank : Fin m → Nat}

def constant (rank : Fin m → Nat) : Option (Tree rank) :=
  match (names m).find? fun i => rank i == 0 with
  | none => none
  | some g =>
    if h : rank g = 0 then some (.node g fun i => False.elim (by have := i.isLt; omega))
    else none

theorem constant_iff (rank : Fin m → Nat) :
    (constant rank).isSome = true ↔ Nonempty (Tree rank) := by
  constructor
  · intro h
    obtain ⟨t,_⟩ := Option.isSome_iff_exists.mp h
    exact ⟨t⟩
  · rintro ⟨t⟩
    obtain ⟨z⟩ := has_zero t
    rw [constant]
    split
    · rename_i no
      exact (List.find?_eq_none.mp no z.letter (mem_names _)
        (beq_iff_eq.mpr z.nullary)).elim
    · rename_i g ok
      have hit := List.find?_some ok
      have eq : rank g = 0 := eq_of_beq hit
      rw [dif_pos eq]
      rfl

theorem unique_tree (few : m < 2) (t u : Tree rank) : t = u := by
  induction t generalizing u with
  | node g args ih =>
    cases u with
    | node f ys =>
      have equal : f = g := by omega
      subst f
      congr 1
      funext j
      exact ih j _

variable (U : Fin n → Prop) (base : Tree rank)
  (D C : Constraint rank (Fin n))

include base in
theorem trivial_answer (few : m < 2) :
    Valid U (reopen ([] : Constraint rank (Fin n))) ∧
      Answers (fun _ : Unit => D) (fun _ => C)
        (projects (reopen ([] : Constraint rank (Fin n)))) := by
  have empty (g : Fin n ⊕ Empty → Tree rank) : Holds (reopen []) g := by simp [Holds,reopen]
  constructor
  · exact fun _ => ⟨fun _ _ => base,
      ⟨fun _ _ _ => unique_tree few _ _,fun _ _ _ _ _ => rfl⟩,fun _ => empty _⟩
  · exact fun _ =>
      ⟨⟨fun _ => base,⟨Empty.elim,empty _⟩,fun _ _ => unique_tree few _ _⟩,
        fun _ _ _ _ _ => unique_tree few _ _⟩

variable [DecidablePred U]

def decideRanked : Option (Constraint rank (Fin n)) :=
  if m < 2 then some [] else (run U (names m) base D C).map compact

def alphabet (many : ¬ m < 2) : Alphabet rank :=
  ⟨base,⟨0,by omega⟩,⟨1,by omega⟩,by intro eq; have := congrArg Fin.val eq; contradiction⟩

theorem ranked_sound {E : Constraint rank (Fin n)}
    (yes : decideRanked U base D C = some E) :
    Valid U (reopen E) ∧
      Answers (fun _ : Unit => D) (fun _ => C) (projects (reopen E)) := by
  unfold decideRanked at yes
  split at yes
  · cases yes
    exact trivial_answer U base D C (by assumption)
  · rename_i many
    obtain ⟨F,ok,rfl⟩ := Option.map_eq_some'.mp yes
    rw [reopen_compact]
    exact run_sound U _ base D C mem_names (alphabet base many) ok

theorem ranked_iff :
    (decideRanked U base D C).isSome = true ↔
      HasPrefixAnswer U (fun _ : Unit => D) (fun _ => C) := by
  unfold decideRanked
  split
  · rename_i few
    exact ⟨fun _ => ⟨Empty,_,trivial_answer U base D C few⟩,fun _ => rfl⟩
  · rename_i many
    rw [Option.isSome_map']
    exact run_iff U _ base D C mem_names (alphabet base many)

end JCA.Decision.Syntax
