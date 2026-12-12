import JCA.Designated.Relabel
import JCA.Designated.Enumerate

namespace JCA.Designated.Seed
open Pattern Certificate

variable {S X Y : Type} {rank : S → Nat} {n m : Nat}

def parts : Tree rank → List (Tree rank)
  | .node g args => .node g args :: (List.ofFn fun i => parts (args i)).flatten

theorem root_part (t : Tree rank) : t ∈ parts t := by
  cases t; exact .head _

theorem sub_part {p : Pattern rank X} {x : X} (h : occurs x p) (t : X → Tree rank) :
    t x ∈ parts (p.eval t) := by
  induction p with
  | hole y =>
    cases (show x = y from h)
    exact root_part _
  | node g args ih =>
    obtain ⟨i,m⟩ := h
    exact .tail _ (List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,ih i m⟩)

/-- Possible right sides if the value of their head is a given tree.
    All variable leaves come from the finite list of available names. -/
def cuts (xs : List X) : Tree rank → List (Pattern rank X)
  | .node g args => xs.map hole ++ (Decision.tuples (rank g) fun i =>
    cuts xs (args i)).map (node g)

theorem cut (xs : List X) (all : ∀ x, x ∈ xs) (p : Pattern rank X) (θ : X → Tree rank) :
    p ∈ cuts xs (p.eval θ) := by
  induction p with
  | hole x =>
    rw [eval]
    cases θ x
    exact List.mem_append_left _ (List.mem_map.mpr ⟨_,all x,rfl⟩)
  | node g args ih =>
    exact List.mem_append_right _ (List.mem_map.mpr ⟨args,(Decision.mem_tuples ..).mpr ih,rfl⟩)

def slots (n m : Nat) : List (Var n (Fin m)) :=
  (names n).map Sum.inl ++ (names m).map Sum.inr

theorem slot (x : Var n (Fin m)) : x ∈ slots n m := by
  cases x <;> simp [slots]

theorem slots_length : (slots n m).length = n + m := by simp [slots,names]

variable (a : Tree rank) (Q : Maximal.Tuple rank n X)

def sample (i : Fin n) := (Q i).eval (fun _ => a)

def anchors := a :: (names n).flatMap fun i => parts (sample a Q i)

theorem sample_mem (i) : sample a Q i ∈ anchors a Q :=
  .tail _ (List.mem_flatMap.mpr ⟨i,mem_names i,root_part _⟩)

def Anchored (E : Matrix rank n Y) :=
  ∃ θ, Holds E θ ∧ ∀ x, θ x ∈ anchors a Q

def bodies (m : Nat) := (anchors a Q).flatMap (cuts (slots n m))

theorem body_mem {θ : Var n (Fin m) → Tree rank} (p : Pattern rank (Var n (Fin m)))
    (h : p.eval θ ∈ anchors a Q) : p ∈ bodies a Q m :=
  List.mem_flatMap.mpr ⟨_,h,cut _ slot p θ⟩

end JCA.Designated.Seed
