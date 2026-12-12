import JCA.Programs.Pin

namespace JCA.Programs.Fixed.Pin
open Binary Chains

variable {I C X : Type} [DecidableEq I] [DecidableEq C] (M : System I C X)

abbrev Sym (I C : Type) := Letter (Option I) C ⊕ Goal

/-- Read back a tree written in the reference colour. Malformed trees
    are irrelevant to the left inverse and receive the default leaf. -/
def reader : Algebra (Sym I C) (Data C) where
  fallback _ := .leaf M.base
  op
    | .inl (.atom _ c), _ => .leaf c
    | .inl .fork, [l,r] => .fork l r
    | _,_ => .leaf M.base

/-- This is the ground tree supplied in the one blank. -/
def word (w : Data C) : Raw := code M.augment.alphabet (Chains.copy none w)

theorem word_leaf (c : C) :
    word M (.leaf c) = suffix M.augment.alphabet 0 (.inl (.atom none c)) [] := by
  rw [word,code,Chains.copy,atom,encode]
  rfl

theorem word_fork (l r : Data C) :
    word M (.fork l r) = suffix M.augment.alphabet 0 (.inl .fork) [word M l,word M r] := by
  rw [word,code,Chains.copy,fork,encode]
  rfl

theorem read_word (w : Data C) :
    decode M.augment.alphabet (reader M) (word M w) 0 = w := by
  induction w with
  | leaf c =>
    rw [word_leaf,decode_suffix _ _ (Nat.zero_le _) _ _ rfl]
    rfl
  | fork l r hl hr =>
    rw [word_fork,decode_suffix _ _ (Nat.zero_le _) _ _ rfl]
    simp only [List.map_cons,List.map_nil,hl,hr]
    rfl

theorem word_inj {u v : Data C} (eq : word M u = word M v) : u = v := by
  have same := congrArg (fun t => decode M.augment.alphabet (reader M) t 0) eq
  simpa only [read_word] using same

theorem one_word (w : Data C) : One (word M w) :=
  one_encode (fun x => nomatch x) _

theorem input_inj {u v : Data C}
    (eq : Signature.ground (word M u) = Signature.ground (word M v)) : u = v := by
  have h := congrArg Signature.back eq
  rw [Signature.back_ground (one_word M u),Signature.back_ground (one_word M v)] at h
  exact word_inj M h

theorem paint_word {Y : Type} (d : Option I × X → Bin Y) (w : Data C) :
    encode M.augment.alphabet d (paint none (ground w)) = constTree (word M w) := by
  induction w with
  | leaf c =>
    rw [ground,paint,atom,encode,word_leaf,constTree,suffix_sub]
    rfl
  | fork l r hl hr =>
    rw [ground,paint,fork,encode,word_fork,constTree,suffix_sub]
    change suffix M.augment.alphabet 0 (.inl .fork) [encode M.augment.alphabet d
      (paint none (ground l)),encode M.augment.alphabet d (paint none (ground r))] = _
    rw [hl,hr]
    rfl

end JCA.Programs.Fixed.Pin
