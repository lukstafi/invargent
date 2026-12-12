import Std

namespace JCA.DAG

abbrev Bits := List Bool

/-- A successful parser explains the whole consumed prefix. The converse
    includes the ability to decode a value with arbitrary trailing data. -/
structure Codec (α : Type) where
  pack : α → Bits
  read : Bits → Option (α × Bits)
  spec : ∀ s v t, read s = some (v,t) ↔ s = pack v ++ t

namespace Codec

def unary (n : Nat) : Bits := List.replicate n true ++ [false]

private def tally : Nat → Bits → Option (Nat × Bits)
  | _, [] => none
  | a, false :: s => some (a,s)
  | a, true :: s => tally (a+1) s

private theorem tally_iff (s : Bits) (a n : Nat) (t : Bits) :
    tally a s = some (n,t) ↔ ∃ d, n = a+d ∧ s = unary d ++ t := by
  induction s generalizing a with
  | nil =>
    simp [tally,unary]
  | cons b s ih =>
    cases b
    · simp only [tally,Option.some.injEq,Prod.mk.injEq]
      constructor
      · rintro ⟨rfl,rfl⟩; exact ⟨0,rfl,rfl⟩
      · rintro ⟨_|d,e,h⟩
        · exact ⟨e.symm,(List.cons.inj h).2⟩
        · simp [unary,List.replicate_succ] at h
    · rw [tally,ih]
      constructor
      · rintro ⟨d,rfl,rfl⟩
        exact ⟨d+1,by omega,by simp [unary,List.replicate_succ]⟩
      · rintro ⟨_|d,e,h⟩
        · cases h
        · exact ⟨d,by omega,by simpa [unary,List.replicate_succ] using h⟩

def nat : Codec Nat where
  pack := unary
  read := tally 0
  spec s v t := by simp [tally_iff]

@[simp] theorem nat_size (n : Nat) : (nat.pack n).length = n+1 := by simp [nat,unary]

def index (n : Nat) : Codec (Fin n) where
  pack i := nat.pack i.val
  read s := do
    let (i,t) ← nat.read s
    if h : i < n then some (⟨i,h⟩,t) else none
  spec s i t := by
    constructor
    · intro h
      cases e : nat.read s with
      | none => simp [e] at h
      | some p =>
        obtain ⟨j,r⟩ := p
        simp only [e,Option.bind_eq_bind,Option.bind] at h
        split at h
        · cases h; exact (nat.spec ..).mp e
        · contradiction
    · rintro rfl
      simp [(nat.spec _ i.val t).mpr rfl,i.isLt]

theorem index_size {n : Nat} (i : Fin n) : ((index n).pack i).length ≤ n := by
  change (nat.pack i.val).length ≤ n
  rw [nat_size]
  exact i.isLt


variable {α : Type} (C : Codec α)

private def many : Nat → Bits → Option (List α × Bits)
  | 0, s => some ([],s)
  | n+1, s => do
    let (a,r) ← C.read s
    let (xs,t) ← many n r
    some (a::xs,t)

private theorem many_iff (n : Nat) (s : Bits) (xs : List α) (t : Bits) :
    many C n s = some (xs,t) ↔ xs.length = n ∧ s = xs.flatMap C.pack ++ t := by
  induction n generalizing s xs with
  | zero => cases xs <;> simp [many]
  | succ n ih =>
    rw [many]
    constructor
    · intro h
      obtain ⟨⟨a,r⟩,e,k⟩ := Option.bind_eq_some.mp h
      obtain ⟨⟨ys,u⟩,p,v⟩ := Option.bind_eq_some.mp k
      cases v
      obtain ⟨len,rfl⟩ := (ih ..).mp p
      simp [len,(C.spec ..).mp e]
    · rintro ⟨len,rfl⟩
      cases xs with
      | nil => contradiction
      | cons a ys =>
        simp only [List.flatMap_cons,List.append_assoc]
        exact Option.bind_eq_some.mpr
          ⟨(a,_),(C.spec ..).mpr rfl,Option.bind_eq_some.mpr
            ⟨(ys,t),(ih ..).mpr ⟨Nat.succ.inj len,rfl⟩,rfl⟩⟩

def vec (n : Nat) : Codec (Vector α n) where
  pack v := v.toList.flatMap C.pack
  read s := do
    let (xs,t) ← C.many n s
    if h : xs.length = n then some (⟨xs.toArray,by simpa using h⟩,t) else none
  spec s v t := by
    constructor
    · intro h
      obtain ⟨⟨xs,u⟩,read,eq⟩ := Option.bind_eq_some.mp h
      obtain ⟨len,rfl⟩ := (C.many_iff ..).mp read
      dsimp only at eq
      rw [dif_pos len] at eq
      cases eq
      simp
    · rintro rfl
      apply Option.bind_eq_some.mpr
      refine ⟨(v.toList,t),(C.many_iff ..).mpr ⟨v.length_toList,rfl⟩,?_⟩
      simp

private theorem many_size {b : Nat} (le : ∀ a, (C.pack a).length ≤ b) (xs : List α) :
    (xs.flatMap C.pack).length ≤ xs.length * b := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add ih (le a)

theorem vec_size {b n : Nat} (le : ∀ a, (C.pack a).length ≤ b) (v : Vector α n) :
    ((C.vec n).pack v).length ≤ n * b := by
  simpa only [Vector.length_toList] using C.many_size le v.toList

end Codec
end JCA.DAG
