import JCA.Turing.Compiler

namespace JCA.Turing
open Stacks

variable {Q A : Type} (M : Machine Q A) (qs : Binary.Cover Q) (alphabet : Binary.Cover A)

private theorem flat_length {X Y : Type} (xs : List X) (f : X → List Y) (n : Nat)
    (h : ∀ x, (f x).length = n) : (xs.flatMap f).length = xs.length*n := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [h,ih,Nat.succ_mul,Nat.add_comm]

theorem states_length :
    (states qs alphabet).items.length = 3 + qs.items.length*(2 + alphabet.items.length*2) := by
  simp only [states,List.length_append,List.length_cons,List.length_nil]
  congr 1
  apply flat_length
  intro q
  simp only [List.length_append,List.length_cons,List.length_nil]
  congr 1
  exact flat_length _ _ _ (fun _ => rfl)

/-- Count defined transitions. Cover entries are counted with their
    multiplicities, as they are in the generated list of edges. -/
def entries (rows : List Q) :=
  (rows.map fun q => alphabet.items.countP fun a => (M.next q a).isSome).sum

private def block (s : State Q A) := Command.edges alphabet s (code M s)

private theorem scans (q : Q) (xs : List A) :
    (xs.flatMap fun a => block M alphabet (.scan q a) ++ block M alphabet (.resume q a)).length =
      xs.length + xs.countP fun a => (M.next q a).isSome := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.flatMap_cons,List.length_append,ih,List.length_cons,List.countP_cons]
    cases e : M.next q a with
    | none => simp [block,code,e,respond,Command.edges]; omega
    | some t =>
      obtain ⟨q',b,d⟩ := t
      cases d <;> simp [block,code,e,respond,Command.edges] <;> omega

private theorem rows_length (rows : List Q) :
    (rows.flatMap fun q =>
      (block M alphabet (.main q) ++ block M alphabet (.turn q)) ++
      (alphabet.items.flatMap fun a =>
        block M alphabet (.scan q a) ++ block M alphabet (.resume q a))).length =
    rows.length*(3*alphabet.items.length+2) + entries M alphabet rows := by
  induction rows with
  | nil => simp [entries]
  | cons q rows ih =>
    rw [List.flatMap_cons,List.length_append,ih,List.length_append,List.length_append,
      scans,List.length_cons,Nat.succ_mul rows.length]
    simp [block,code,Command.edges,entries]
    omega

theorem edges_length :
    (compile M qs alphabet).length =
      2*(alphabet.items.length+1) + qs.items.length*(3*alphabet.items.length+2) +
        entries M alphabet qs.items := by
  have rows := rows_length M alphabet qs.items
  unfold compile Command.program states
  change (([State.drainL,.drainR,.stop] ++ _).flatMap (block M alphabet)).length = _
  rw [List.flatMap_append,List.length_append,List.flatMap_assoc]
  simp only [List.flatMap_assoc,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  rw [rows]
  simp [block,code,sweep,Command.edges]
  omega

theorem entries_bound (rows : List Q) :
    entries M alphabet rows ≤ rows.length * alphabet.items.length := by
  induction rows with
  | nil => simp [entries]
  | cons q rows ih =>
    have h := List.countP_le_length (l := alphabet.items) (p := fun a => (M.next q a).isSome)
    simp only [entries,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul] at *
    omega

theorem edges_bound :
    (compile M qs alphabet).length ≤
      2*(alphabet.items.length+1) + qs.items.length*(4*alphabet.items.length+2) := by
  rw [edges_length,show 4*alphabet.items.length+2 =
    (3*alphabet.items.length+2) + alphabet.items.length by omega,Nat.mul_add qs.items.length (3*alphabet.items.length+2) alphabet.items.length]
  have := entries_bound M alphabet qs.items
  omega

end JCA.Turing
