import InvarGenT.Native.DotprodSafety

namespace InvarGenT.Native.Dotprod.Machine
open Arrays Controls Runtime

inductive Addr where
  | num (i : Int)
  | arr (a : Nat)
  | slot (a i : Nat)
  | fn
  | prim (x : Name)

def entry : Store Addr
  | 1 => .prim 0
  | 2 => .arr 0
  | 3 => .arr 1
  | 4 => .prim 1
  | _ => .num 0

def outer (n : Nat) := entry.extend [(6,.num n)]
def saved (n : Nat) := (outer n).push 5 .fn
def frame (n i : Nat) := (saved n).extend [(0,.num i)]

def table (n m : Nat) : Table Addr where
  len a := if a = 0 then n else m
  elem _ := .bool
  slot a i := .slot a i.val

def heap (w n m : Nat) : Heap Addr
  | .num i => .integer (wrap w i)
  | .arr a => (table n m).value a
  | .slot _ i => .boolean (i % 2 == 0)
  | .fn => .closure (saved n) loop
  | .prim x => .primitive x

def calls (w n m : Nat) := (table n m).Call (heap w n m)
abbrev Executes (w n m : Nat) := Run ⟨w,true⟩ (heap w n m) (calls w n m)
abbrev Visits (w n m : Nat) := Path ⟨w,true⟩ (heap w n m) (calls w n m) entry
abbrev Fails (w n m : Nat) := Bad ⟨w,true⟩ (table n m).Spec plain (heap w n m) (calls w n m)

variable {w n m i : Nat}

theorem represented (w n m : Nat) : Represented w (heap w n m) := by
  intro v z h
  cases v <;> cases h
  exact wrap_fits _ _

theorem supplied (w n m : Nat) : Provided (table n m) (heap w n m) entry :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem contents (w n m : Nat) :
    (table n m).Contents plain ((Config.mk w true).view (heap w n m)) :=
  fun _ _ => Has.close (.boolean _)

theorem exact_nat (rep : Fits w n) (le : i ≤ n) : Fits w i := by
  have p : (0 : Int) < 2^w := Int.pow_pos (by decide)
  unfold Fits at *
  omega

theorem stored {z : Int} (fit : Fits w z) :
    heap w n m (.num z) = .integer z := congrArg Node.integer (wrap_iff.mpr fit)

theorem array_length (rep : Fits w n) : Executes w n m entry size (.num n) :=
  .call (x := 0) (.var 1) (.var 2) rfl (Table.Call.length (a := 0) rfl (stored rep))

theorem left_read (rep : Fits w n) (h : i < n) :
    Executes w n m (frame n i) (read 2) (.slot 0 i) :=
  .call (x := 2)
    (.call (x := 1) (v := .prim 2) (.var 4) (.var 2) rfl (Table.Call.get (a := 0) rfl rfl))
    (.var 0) rfl (Table.Call.read (a := 0) ⟨i,h⟩ (stored (exact_nat rep (by omega : i ≤ n))))

theorem right_read (rep : Fits w n) (h : i < n) (r : i < m) :
    Executes w n m (frame n i) (read 3) (.slot 1 i) :=
  .call (x := 3)
    (.call (x := 1) (v := .prim 3) (.var 4) (.var 3) rfl (Table.Call.get (a := 1) rfl rfl))
    (.var 0) rfl (Table.Call.read (a := 1) ⟨i,r⟩ (stored (exact_nat rep (by omega : i ≤ n))))

theorem increment (rep : Fits w n) (h : i < n) :
    Executes w n m (frame n i) (.add (.var 0) (.lit 1)) (.num (i+1 : Nat)) := by
  have one : Fits w 1 := exact_nat rep (by omega : 1 ≤ n)
  exact .add (.var 0) (.lit (v := .num 1) (stored one))
    (stored (exact_nat rep (by omega : i ≤ n))) (stored one) (.inl rfl) rfl

def Guard (w n m i : Nat) (j : Fin 2) :=
  Pass ⟨w,true⟩ (heap w n m) (calls w n m) (frame n i)
    (left j ⟨0,Nat.zero_lt_succ 0⟩) (right j ⟨0,Nat.zero_lt_succ 0⟩)

theorem continue_guard (rep : Fits w n) (h : i < n) : Guard w n m i 1 := by
  have p : (0 : Int) < 2^w := Int.pow_pos (by decide)
  have neg : Fits w (-1) := by unfold Fits; omega
  have bound : Fits w ((n:Int)+(-1)) := by unfold Fits at *; omega
  exact ⟨.num i,.num ((n:Int)+(-1)),i,(n:Int)+(-1),.var 0,
    .add (.var 6) (.lit (v := .num (-1)) (stored neg)) (stored rep) (stored neg) (.inl rfl) rfl,
    stored (exact_nat rep (by omega : i ≤ n)),stored bound,by omega⟩

theorem done_guard (rep : Fits w n) : Guard w n m n 0 :=
  ⟨.num n,.num n,n,n,.var 6,.var 0,stored rep,stored rep,Int.le_refl _⟩

end InvarGenT.Native.Dotprod.Machine
