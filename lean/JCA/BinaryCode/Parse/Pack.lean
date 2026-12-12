import JCA.BinaryCode.Parse.Pair

namespace JCA.BinaryCode
open RationalReplay

/-- Read the declared number of arguments. The final remainder is
    ignored, since a generated pair can change an atom into a wrapper. -/
noncomputable def unpack : (n : Nat) → B → Option (Fin n → B)
  | 0, _ => some Fin.elim0
  | n+1, t =>
    match split t with
    | none => none
    | some (x,tail) =>
      match unpack n tail with
      | none => none
      | some xs => some (Fin.cases (motive := fun _ => B) x xs)

@[simp] theorem unpack_pack {n : Nat} (xs : Fin n → B) :
    unpack n (bin.pack (List.ofFn xs)) = some xs := by
  induction n with
  | zero =>
    rw [unpack]; apply congrArg; funext i; exact nomatch i
  | succ n ih =>
    simp only [List.ofFn_succ,Ops.pack,unpack,split_pair,ih]
    apply congrArg
    funext i
    cases i using Fin.cases <;> rfl

theorem unpack_desc {n : Nat} {t : B} {xs : Fin n → B}
    (h : unpack n t = some xs) (i : Fin n) : Desc (xs i) t := by
  induction n generalizing t with
  | zero => exact nomatch i
  | succ n ih =>
    rw [unpack] at h
    split at h
    · contradiction
    · rename_i x tail eq
      split at h
      · contradiction
      · rename_i ys found
        obtain rfl := Option.some.inj h
        cases i using Fin.cases with
        | zero => exact (split_desc eq).1
        | succ i => exact (ih found i).trans (split_desc eq).2

theorem unpack_sync {Q : Type} {l r : Q → B} (ok : Safe l r)
    {x y : B} (h : Generated l r x y) (n : Nat) :
    (unpack n x = none ∧ unpack n y = none) ∨
      ∃ xs ys, unpack n x = some xs ∧ unpack n y = some ys ∧
        ∀ i, Generated l r (xs i) (ys i) := by
  induction n generalizing x y with
  | zero => exact .inr ⟨_,_,rfl,rfl,fun i => nomatch i⟩
  | succ n ih =>
    rcases split_sync ok h with ⟨ex,ey⟩ | ⟨a,b,c,d,ex,ey,heads,tails⟩
    · exact .inl (by simp [unpack,ex,ey])
    · rcases ih tails with ⟨eb,ed⟩ | ⟨xs,ys,eb,ed,each⟩
      · exact .inl (by simp [unpack,ex,ey,eb,ed])
      · right
        simp only [unpack,ex,ey,eb,ed]
        refine ⟨_,_,rfl,rfl,?_⟩
        intro i
        cases i using Fin.cases with
        | zero => exact heads
        | succ i => exact each i

end JCA.BinaryCode
