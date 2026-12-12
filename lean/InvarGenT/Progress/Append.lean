import InvarGenT.Progress.Curried

namespace InvarGenT.Progress.Lists
open Runtime Indexed Indexed.Append

variable {v : Address} {xs : List Address} {saved ρ : Env} {x y : Name}

theorem call_depth (spine : Spine v xs) (d : Nat) (closed : Bound saved ρ) (arg : ρ x = v) :
    machine.run d ρ (applyTo x y) =
      if 2 * xs.length + 3 ≤ d then .value (join xs (ρ y)) else .cutoff := by
  induction spine generalizing d ρ x y with
  | nil eq =>
    match d with
    | 0 | 1 | 2 => rfl
    | n+3 =>
      simp only [List.length_nil,if_pos (show 2 * 0 + 3 ≤ n + 3 by omega)]
      subst_vars
      exact base_case n closed eq
  | @cons v h t tail eq st ih =>
    match d with
    | 0 | 1 | 2 =>
      rw [if_neg (by simp)]
      rfl
    | n+3 =>
      have step : machine.heap (ρ x) = .block cons.ctor (pair h t) := arg.symm ▸ eq
      let δ := inside saved h t (ρ y)
      have also : Bound saved δ := by
        have e := closed.1
        rw [closed.2] at e
        exact ⟨e,rfl⟩
      rw [recursive_case n closed step,ih (n+1) also (x := 2) (y := 3) rfl]
      by_cases le : 2 * tail.length + 3 ≤ n+1
      · rw [if_pos le,if_pos (by simp; omega)]
        rfl
      · rw [if_neg le,if_neg (by simp; omega)]
        rfl

def init (ρ : Env) :=
  ρ.push 0 (machine.recursive ρ 0 body.erase)

theorem recursive (ρ : Env) : Bound (init ρ) (init ρ) := by
  have built := mem.recursive ρ 0 body.erase main_fn trivial trivial
  cases built with
  | closure h => exact ⟨h,rfl⟩

/-- The first input determines the exact fuel threshold. Append copies
    the left spine and reuses the entire right argument as its tail. -/
theorem cost (a b : Int) (spine : Spine (ρ 4) xs) (d : Nat) :
    machine.run d ρ (job a b).program =
      if 2 * xs.length + 4 ≤ d then .value (join xs (ρ 5)) else .cutoff := by
  cases d with
  | zero => rw [if_neg (by omega)]; rfl
  | succ d =>
    change machine.run d (init ρ) (applyTo 4 5) = _
    rw [call_depth spine d (recursive ρ) rfl]
    by_cases le : 2 * xs.length + 3 ≤ d
    · rw [if_pos le,if_pos (by omega)]; rfl
    · rw [if_neg le,if_neg (by omega)]

end InvarGenT.Progress.Lists

namespace InvarGenT.Progress.Lists
open Runtime Indexed Indexed.Append

def initial (l r : Address) : Env := (blank.push 5 r).push 4 l

theorem inputs {a b : Int} {l r : Address}
    (left : Has (invariant [0]) noExternals machine.heap l (.data 0 [] [a]))
    (right : Has (invariant [0]) noExternals machine.heap r (.data 0 [] [b])) :
    Models (Has (invariant [0]) noExternals machine.heap) (initial l r)
      (global (job a b).globals) := by
  simp only [job,global_cons]
  apply Models.push
  · apply Models.push
    · exact fun _ _ h => h.elim
    · rintro _ ⟨_,_,rfl⟩
      exact right
  · rintro _ ⟨_,_,rfl⟩
    exact left

/-- The theorem applies to arbitrary typed arguments in the path heap,
    including arguments with physically shared list cells. -/
theorem total {a b : Int} {l r : Address}
    (left : Has (invariant [0]) noExternals machine.heap l (.data 0 [] [a]))
    (right : Has (invariant [0]) noExternals machine.heap r (.data 0 [] [b])) :
    ∃ xs ys, Spine l xs ∧ Spine r ys ∧ (xs.length : Int) = a ∧ (ys.length : Int) = b ∧
      Spine (join xs r) (xs ++ ys) ∧
      Has (invariant [0]) noExternals machine.heap (join xs r) (.data 0 [] [a+b]) ∧
      Eval machine.heap machine.calls (initial l r) (job a b).program (join xs r) ∧
      ∀ d, machine.run d (initial l r) (job a b).program =
        if 2 * a.toNat + 4 ≤ d then .value (join xs r) else .cutoff := by
  obtain ⟨xs,sx,lx⟩ := spine_of left
  obtain ⟨ys,sy,ly⟩ := spine_of right
  have runs := cost (ρ := initial l r) a b sx
  have yes : machine.run (2*xs.length + 4) (initial l r) (job a b).program = .value (join xs r) := by
    rw [runs,if_pos (Nat.le_refl _)]
    rfl
  have typing := linked Linear.trusted (any_client a b) (fun _ => 0)
  rw [show (job a b).signature = signature from rfl,inferred] at typing
  obtain ⟨eval,typed⟩ := Machine.returned mem services (inventory a b)
    (inputs left right) typing yes
  refine ⟨_,_,sx,sy,lx,ly,sy.joined xs,typed,eval,fun d => ?_⟩
  rw [runs,show a.toNat = xs.length by omega]
  rfl

theorem exact_output (xs ys : List Int) (d : Nat) :
    machine.run d (initial (encode xs) (encode ys)) (application xs ys).program =
      if 2 * xs.length + 4 ≤ d then .value (encode (xs ++ ys)) else .cutoff := by
  unfold application
  rw [cost _ _ (encode_spine xs),List.length_map]
  simp only [encode,join,List.map_append,List.foldr_append]
  rfl

end InvarGenT.Progress.Lists

namespace InvarGenT.Progress.Lists
open Runtime Indexed Indexed.Append

/-- Read at most n list cells, then demand Nil. -/
def readBack (v : Address) : Nat → Outcome (List Int)
  | 0 => match v [] with
    | .block 0 => .value []
    | _ => .fault .shape
  | n+1 => match v [], v [0] with
    | .block 2, .integer x =>
      readBack (v.child 1) n >>= fun xs => .value (x::xs)
    | _, _ => .fault .shape

theorem roundtrip (xs : List Int) : readBack (encode xs) xs.length = .value xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (readBack (encode xs) xs.length >>= fun tail => .value (x::tail)) = _
    rw [ih]
    rfl

def evaluate (d : Nat) (xs ys : List Int) : Outcome (List Int) :=
  machine.run d (initial (encode xs) (encode ys)) (application xs ys).program >>= fun v =>
    readBack v (xs.length + ys.length)

theorem exact_result (d : Nat) (xs ys : List Int) :
    evaluate d xs ys = if 2 * xs.length + 4 ≤ d then .value (xs ++ ys) else .cutoff := by
  rw [evaluate,exact_output]
  split
  · rw [← List.length_append]
    exact roundtrip _
  · rfl

end InvarGenT.Progress.Lists
