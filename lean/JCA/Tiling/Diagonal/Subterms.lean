import JCA.Tiling.Diagonal.Positive

namespace JCA.Tiling
open TwoObservations
open Binary.Signature (arity)

variable {X Y S T E C A B : Type} {N : Net S T E C A B}

/-- A branch that runs past a leaf stays at that leaf. -/
def child : Term X → Bool → Term X
  | .fork l r, b => if b then r else l
  | t, _ => t

def walk (t : Term X) : Bits → Term X
  | [] => t
  | b::p => walk (child t b) p

theorem walk_append (t : Term X) (p q : Bits) :
    walk t (p++q) = walk (walk t p) q := by
  induction p generalizing t <;> simp_all [walk]

@[simp] theorem walk_label (x : X) (p : Bits) : walk (.label x) p = .label x := by
  induction p <;> simp_all [walk,child]

@[simp] theorem walk_atom (p : Bits) : walk (.atom : Term X) p = .atom := by
  induction p <;> simp_all [walk,child]

theorem walk_render (d : Nat) (f : Bits → Term X) (p : Bits) (len : p.length = d) :
    walk (render d f) p = f p := by
  subst d
  induction p generalizing f with
  | nil => rfl
  | cons b p ih =>
    cases b
    · exact ih fun q => f (false::q)
    · exact ih fun q => f (true::q)

def branch : Pattern arity X → Bool → Pattern arity X
  | .node true f, b => f (if b then ⟨1,by decide⟩ else ⟨0,by decide⟩)
  | t, _ => t

def descend (t : Pattern arity X) : Bits → Pattern arity X
  | [] => t
  | b::p => descend (branch t b) p

theorem walk_parse (t : Pattern arity X) (p : Bits) :
    walk (parse t) p = parse (descend t p) := by
  induction p generalizing t with
  | nil => rfl
  | cons b p ih =>
    rw [walk,descend]
    have eq : child (parse t) b = parse (branch t b) := by
      cases t with
      | hole => rfl
      | node g => cases g <;> cases b <;> rfl
    rw [eq,ih]

namespace Net

theorem Tuple.frozen (P : N.Tuple X) (t : Term X) (p : Bits) :
    walk (observe P.freeze t) p = observe P.freeze (walk t p) := by
  induction t generalizing p with
  | atom => simp [observe]
  | label x =>
    rw [walk_label,observe]
    unfold freeze
    split <;> simp
  | fork l r ih jh =>
    cases p with
    | nil => rfl
    | cons b p => cases b <;> simp [walk,observe,child,ih,jh]

/-- In a successful target-array checker, each generator that can
    occupy a whole perfect subtree has an atomic storage image. This
    prevents a large subtree from being introduced by a substitution. -/
theorem atomic (t : T) (j : Bool) (x : N.Input) (d : Nat)
    (test : N.view false x = perfect (N.marker (.target t) j) d) :
    ∃ y, N.view true x = .label y := by
  cases x with
  | raw => exact ⟨_,rfl⟩
  | check =>
    rw [view]
    split <;> exact ⟨_,rfl⟩
  | transfer => exact (not_raw _ _ _ _ test).elim
  | reg k i r =>
    cases eq : k.side with
    | true => exact ⟨_,by rw [view,if_pos eq.symm]⟩
    | false =>
      rw [view,if_pos eq.symm] at test
      have name := (perfect_inj (n := 0) (x := .reg k i r) test).1
      have same := (Input.reg.inj name).1
      rw [same] at eq
      contradiction

theorem visible (t : T) (j : Bool) (u : Term N.Input) (d : Nat)
    (test : observe (N.view false) u = perfect (N.marker (.target t) j) d) (p : Bits) :
    walk (observe (N.view true) u) p = observe (N.view true) (walk u p) := by
  induction u generalizing p d with
  | atom => simp [observe]
  | label x =>
    obtain ⟨y,h⟩ := atomic t j x d test
    rw [walk_label,observe,h,walk_label]
  | fork l r ih jh =>
    cases d with
    | zero => contradiction
    | succ d =>
      have a := TwoObservations.Tree.fork.inj test
      cases p with
      | nil => rfl
      | cons b p =>
        cases b
        · exact ih d a.1 p
        · exact jh d a.2 p

end Net

theorem length_of_injection {n : Nat} (xs : List X) (f : Fin n → X)
    (member : ∀ i, f i ∈ xs) (inj : ∀ i j, f i = f j → i = j) : n ≤ xs.length := by
  classical
  induction n generalizing xs with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have haveRest (i : Fin n) : f i.succ ∈ xs.erase (f 0) :=
      (List.mem_erase_of_ne (fun h => i.succ_ne_zero (inj _ _ h))).mpr (member _)
    have len := ih (xs.erase (f 0)) (fun i => f i.succ) haveRest
      (fun i j h => Fin.succ_inj.mp (inj _ _ h))
    rw [List.length_erase_of_mem (member 0)] at len
    have pos := List.length_pos_of_mem (member 0)
    omega

end JCA.Tiling
