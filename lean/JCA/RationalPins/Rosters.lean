import JCA.RationalTrees.Network
import JCA.Instance.Enumeration

namespace JCA.RationalTrees.Pins
open Binary
variable {X Y : Type}

def indices : Cover Idx := ⟨List.ofFn id,fun i => List.mem_ofFn.mpr ⟨i,rfl⟩⟩

def product (xs : Cover X) (ys : Cover Y) : Cover (X × Y) where
  items := xs.items.flatMap fun x => ys.items.map fun y => (x,y)
  complete := by
    rintro ⟨x,y⟩
    exact List.mem_flatMap.mpr ⟨x,xs.complete x,List.mem_map.mpr ⟨y,ys.complete y,rfl⟩⟩

def monitors (xs : Cover X) : Cover (Monitor X) where
  items := xs.both.both.items.map fun a => ⟨a.1.1,a.1.2,a.2⟩
  complete := by
    rintro ⟨x,b,c⟩
    exact List.mem_map.mpr ⟨((x,b),c),xs.both.both.complete _,rfl⟩

def between (i j : Idx) : List Port :=
  (if h : near i j then [.tag i j h,.clock i j h,.payload i j h] else []) ++
  (if h : up i j then [.grow i j h] else [])

def column (j : Idx) : List Port :=
  .stop j :: (if h : bridge j then [.cross j h] else []) ++
    indices.items.flatMap fun i => between i j

def ports : Cover Port where
  items := indices.items.flatMap column
  complete := by
    intro p
    cases p with
    | tag i j h | clock i j h | payload i j h | grow i j h =>
      apply List.mem_flatMap.mpr
      refine ⟨j,indices.complete _,List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨i,indices.complete _,?_⟩)⟩
      simp [between,h]
    | cross j h =>
      exact List.mem_flatMap.mpr ⟨j,indices.complete _,by simp [column,h]⟩
    | stop j =>
      exact List.mem_flatMap.mpr ⟨j,indices.complete _,by simp [column]⟩

def slots (xs : Cover X) := product (monitors xs) ports

def labels (m : Monitor X) (b : Bool) (i : Idx) : List (Letter X) :=
  [.payload m b i,.tag m b i,.clock m b i]

def letters (xs : Cover X) : Cover (Letter X) where
  items := [.atom,.fork,.tick,.cons,.nil] ++
    ((monitors xs).both.items.flatMap fun p =>
      indices.items.flatMap (labels p.1 p.2))
  complete := by
    intro g
    cases g with
    | atom | fork | tick | cons | nil => simp
    | payload m b i | tag m b i | clock m b i =>
      exact List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨(m,b),(monitors xs).both.complete _,List.mem_flatMap.mpr
          ⟨i,indices.complete _,by simp [labels]⟩⟩)

set_option maxRecDepth 4096 in
theorem ports_count : ports.items.length = 248 := by decide

theorem scaled (xs : List X) (f : X → List Y) (n : Nat)
    (all : ∀ x, (f x).length = n) : (xs.flatMap f).length = xs.length * n := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,all,Nat.succ_mul,Nat.add_comm]

theorem doubled (xs : Cover X) : xs.both.items.length = xs.items.length * 2 :=
  scaled _ _ _ (fun _ => rfl)

theorem monitors_count (xs : Cover X) : (monitors xs).items.length = xs.items.length * 4 := by
  rw [monitors,List.length_map,doubled,doubled,Nat.mul_assoc]

theorem slots_count (xs : Cover X) : (slots xs).items.length = xs.items.length * 992 := by
  unfold slots product
  rw [scaled _ _ 248 (by intro; rw [List.length_map,ports_count]),monitors_count,Nat.mul_assoc]

theorem letters_count (xs : Cover X) :
    (letters xs).items.length = 5 + xs.items.length * 384 := by
  unfold letters
  rw [List.length_append,scaled _ _ 48,doubled,monitors_count,Nat.mul_assoc,Nat.mul_assoc]
  · rfl
  · intro x
    rw [scaled _ _ 3 (fun _ => rfl)]
    rfl

end JCA.RationalTrees.Pins
