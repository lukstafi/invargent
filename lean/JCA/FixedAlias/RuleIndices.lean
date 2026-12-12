import JCA.FixedAlias.RuleSize

/- The ordinary output and state markers occupy two consecutive
   blocks after the ports. Their positions can be computed directly
   from the token and state covers, without searching the full alphabet. -/
namespace JCA.FixedAlias
open Chains TwoRigid
variable {C S A B : Type}

private theorem index_map [DecidableEq A] [DecidableEq B] (f : A → B)
    (inj : ∀ x y, f x = f y → x = y) (xs : List A) (z : A) :
    (xs.map f).idxOf (f z) = xs.idxOf z := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,List.idxOf_cons,List.idxOf_cons,ih]
    by_cases h : x = z
    · simp [h]
    · have hf : f x ≠ f z := fun e => h (inj x z e)
      have miss : (x == z) = false := by simpa using h
      have miss' : (f x == f z) = false := by simpa using hf
      simp [miss,miss']

variable (P : Spec C S)

private def before : List (Symbol C S) :=
  [.guard,.ok false false,.ok false true,.ok true false,.ok true true] ++
    P.ports ++ P.machine.constants.items.map .input

private theorem alphabet : P.symbols.items =
    before P ++ (P.machine.constants.items.map (.output false) ++
      (P.machine.constants.items.map (.output true) ++ [])) ++
    (P.machine.states.items.map (.check false) ++ (P.machine.states.items.map (.check true) ++ [])) :=
  rfl

private theorem before_length :
    (before P).length = 5 + 9 * P.machine.constants.items.length := by
  simp [before,P.length_ports]
  omega

variable [DecidableEq C] [DecidableEq S]

theorem output_number (c : C) :
    P.symbols.number (.output false c) =
      5 + 9 * P.machine.constants.items.length + P.machine.constants.number c := by
  have missing : Symbol.output false c ∉ before P := by simp [before,Spec.ports]
  have present : Symbol.output false c ∈
      P.machine.constants.items.map (Symbol.output (S := S) false) :=
    List.mem_map.mpr ⟨_,P.machine.constants.complete c,rfl⟩
  rw [Binary.Cover.number,alphabet,List.idxOf_append,
    if_pos (List.mem_append_right _ (List.mem_append_left _ present)),
    List.idxOf_append,if_neg missing,List.idxOf_append,if_pos present,before_length,
    index_map _ (by intro x y h; cases h; rfl),Nat.add_comm]
  rfl

theorem check_number (s : S) :
    P.symbols.number (.check false s) =
      5 + 11 * P.machine.constants.items.length + P.machine.states.number s := by
  have missing : Symbol.check false s ∉ before P := by simp [before,Spec.ports]
  have present : Symbol.check false s ∈
      P.machine.states.items.map (Symbol.check (C := C) false) :=
    List.mem_map.mpr ⟨_,P.machine.states.complete s,rfl⟩
  rw [Binary.Cover.number,alphabet,List.idxOf_append,if_neg (by simp [missing]),
    List.idxOf_append,if_pos present,index_map _ (by intro x y h; cases h; rfl)]
  simp only [List.length_append,List.length_nil,List.length_map,before_length,
    Binary.Cover.number]
  omega

end JCA.FixedAlias
