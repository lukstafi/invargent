import JCA.Tiling.Torus

namespace JCA.Tiling.Torus
open TwoObservations TwoObservations.Tree

variable {n m : Nat} {B : Type}

/-- One request for each end of a carry-class comparison in each
    direction, and one per letter of the initial word. -/
inductive Request (n m : Nat) where
  | edge (vertical : Bool) (c : Carry n) (bit : Bool)
  | letter (i : Fin m)

namespace Request

def path : Request n m → Bits
  | .edge _ c b => c.path b
  | .letter i => pin n i.val

def board : Request n m → Fin (n+1)
  | .edge v _ _ => stage n v
  | .letter _ => 0

theorem bound (q : Request n m) : q.path.length ≤ n+n := by
  cases q with
  | letter => simp [path]
  | edge v c b => rw [path,c.length]; have := c.bound; omega

abbrev Index (q : Request n m) := Fin q.path.length
abbrev Level (q : Request n m) := Fin (q.path.length+1)

end Request

inductive Source (n : Nat) where
  | rotation (j : Fin n)
  | adjacent (vertical : Bool) (c : Carry n)

inductive Target (n m : Nat) where
  | board (j : Fin (n+1))
  | half (j : Fin n) (bit : Bool)
  | cut (q : Request n m) (i : q.Level)
  | sibling (q : Request n m) (i : q.Index)
  /-- Spare arrays at the final stage for compact initial-row descriptions.
      Their contents are unconstrained in the ordinary word problem. -/
  | block (b : Bool × Bool) (d : Fin (n+1))

def child (q : Request n m) (i : q.Index) (b : Bool) : Target n m :=
  if b = q.path[i.val] then .cut q i.succ else .sibling q i

def final (q : Request n m) : Target n m := .cut q (Fin.last _)

inductive Link (n : Nat) where
  | expand (j : Fin n)
  | project (j : Fin n) (bit : Bool)
  | compare (vertical : Bool) (c : Carry n) (bit : Bool)

def select (b : Bool) (x : B × B) : B := if b then x.2 else x.1

abbrev Network (n m : Nat) (B : Type) :=
  Net (Source n) (Target n m) (Link n) (Fin (n+1)) (B × B) B

/-- All arrays and all maps of the reduction. Different requests may
    name the same path, so we give each its own chain of cuts. -/
def net (n : Nat) (D : Domino B m) : Network n m B where
  source
    | .expand j | .project j _ => .rotation j
    | .compare v c _ => .adjacent v c
  target
    | .expand j => .board j.castSucc
    | .project j b => .half j b
    | .compare v c b => final (.edge v c b)
  alphabet
    | .board j => j
    | .half j _ => j.succ
    | .cut q _ | .sibling q _ => q.board
    | .block _ _ => Fin.last n
  sourceDepth
    | .rotation _ => n+n-1
    | .adjacent _ c => n+n-(c.path false).length
  targetDepth
    | .board _ => n+n
    | .half _ _ => n+n-1
    | .cut _ i => n+n-i.val
    | .sibling _ i => n+n-(i.val+1)
    | .block _ d => d.val
  allowed
    | .rotation _, _ => True
    | .adjacent v _, a => D.legal v a.1 a.2
  image
    | .expand _, a => .pair a.1 a.2
    | .project _ b, a | .compare _ _ b, a => .one (select b a)

def ranks (n : Nat) (D : Domino B m) : (net n D).Ranks where
  src
    | .rotation j => j.val+1
    | .adjacent v _ => (stage n v).val
  tgt := Fin.val
  imageRank e _ _ := by cases e <;> rfl

abbrev Expr (n m : Nat) (B : Type) := Tree (Target n m ⊕ Fin (n+1) × B)
def name (k : Target n m) : Expr n m B := .label (.inl k)

/-- Only target arrays and tile colors occur here. Each side has at
    most one constructor. -/
inductive Fact (n : Nat) (D : Domino B m) : Expr n m B → Expr n m B → Prop where
  | halves (j : Fin n) :
    Fact n D (name (.board j.succ)) (.fork (name (.half j false)) (name (.half j true)))
  | start (q : Request n m) : Fact n D (name (.cut q 0)) (name (.board q.board))
  | split (q : Request n m) (i : q.Index) :
    Fact n D (name (.cut q i.castSucc)) (.fork (name (child q i false)) (name (child q i true)))
  | initial (i : Fin m) : Fact n D (name (final (.letter i))) (.label (.inr (0,D.word i)))

abbrev Contents (n m : Nat) (B : Type) := Target n m → Bits → B

structure Glued (D : Domino B m) (t : Contents n m B) : Prop where
  halves : ∀ (j : Fin n) (b : Bool) (p : Bits), p.length = n+n-1 →
    t (.board j.succ) (b::p) = t (.half j b) p
  start : ∀ (q : Request n m) (p : Bits), p.length = n+n →
    t (.cut q 0) p = t (.board q.board) p
  split : ∀ (q : Request n m) (i : q.Index) (b : Bool) (p : Bits), p.length = n+n-(i.val+1) →
    t (.cut q i.castSucc) (b::p) = t (child q i b) p
  initial : ∀ i : Fin m, t (final (.letter i)) [] = D.word i

variable (n : Nat) (D : Domino B m)

def screen (t : Contents n m B) (k : Target n m) : Tree (net n D).Input :=
  (net n D).tiles ((net n D).alphabet k) ((net n D).targetDepth k) (t k)

theorem divided (c : Fin (n+1)) (d r : Nat) (len : d = r+1)
    (f : Bits → B) (g : Bool → Bits → B) :
    (net n D).tiles c d f =
      .fork ((net n D).tiles c r (g false)) ((net n D).tiles c r (g true)) ↔
    ∀ (b : Bool) (p : Bits), p.length = r → f (b::p) = g b p := by
  subst d
  change (Tree.fork ((net n D).tiles c r (fun p => f (false::p)))
                    ((net n D).tiles c r (fun p => f (true::p))) = _) ↔ _
  rw [Tree.fork.injEq,Net.tiles_eq,Net.tiles_eq]
  constructor
  · rintro ⟨l,h⟩ (_|_)
    · exact l
    · exact h
  · exact fun h => ⟨h false,h true⟩

theorem screen_child (t : Contents n m B) (q : Request n m) (i : q.Index) (b : Bool) :
    screen n D t (child q i b) =
      (net n D).tiles q.board (n+n-(i.val+1)) (t (child q i b)) := by
  unfold child
  split <;> rfl

theorem halves_iff (t : Contents n m B) (j : Fin n) :
    screen n D t (.board j.succ) =
      .fork (screen n D t (.half j false)) (screen n D t (.half j true)) ↔
    ∀ (b : Bool) (p : Bits), p.length = n+n-1 → t (.board j.succ) (b::p) = t (.half j b) p :=
  divided n D j.succ (n+n) (n+n-1) (by have := j.isLt; omega) (t (.board j.succ)) (fun b => t (.half j b))

theorem split_iff (t : Contents n m B) (q : Request n m) (i : q.Index) :
    screen n D t (.cut q i.castSucc) =
      .fork (screen n D t (child q i false)) (screen n D t (child q i true)) ↔
    ∀ (b : Bool) (p : Bits), p.length = n+n-(i.val+1) →
      t (.cut q i.castSucc) (b::p) = t (child q i b) p := by
  rw [screen_child,screen_child]
  have le := q.bound
  exact divided n D q.board (n+n-i.val) (n+n-(i.val+1)) (by omega)
    (t (.cut q i.castSucc)) (fun b => t (child q i b))

theorem initial_iff (t : Contents n m B) (i : Fin m) :
    screen n D t (final (.letter i)) = .label (.raw (.target 0 (D.word i))) ↔
    t (final (.letter i)) [] = D.word i := by
  change (net n D).tiles 0 (n+n-(pin n i.val).length) _ = _ ↔ _
  simp [Net.tiles,render]

theorem holds_iff (t : Contents n m B) :
    (net n D).Holds (Fact n D) ((net n D).view true) (screen n D t) ↔ Glued D t := by
  constructor
  · intro h
    exact ⟨fun j => (halves_iff n D t j).mp (h _ _ (.halves j)),
      fun q => ((net n D).tiles_eq q.board (n+n) (t (.cut q 0)) (t (.board q.board))).mp
        (h _ _ (.start q)),
      fun q i => (split_iff n D t q i).mp (h _ _ (.split q i)),
      fun i => (initial_iff n D t i).mp (h _ _ (.initial i))⟩
  · intro h p q a
    cases a with
    | halves j => exact (halves_iff n D t j).mpr (h.halves j)
    | start q =>
      exact ((net n D).tiles_eq q.board (n+n) (t (.cut q 0)) (t (.board q.board))).mpr (h.start q)
    | split q i => exact (split_iff n D t q i).mpr (h.split q i)
    | initial i => exact (initial_iff n D t i).mpr (h.initial i)

end JCA.Tiling.Torus
