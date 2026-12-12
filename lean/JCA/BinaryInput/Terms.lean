import JCA.BinarySignature
import JCA.RationalWire.Pack
import JCA.DAG.Input

namespace JCA.BinaryInput
open DAG Binary.Signature
variable {n : Nat}

abbrev first : Fin (arity true) := ⟨0,by decide⟩
abbrev second : Fin (arity true) := ⟨1,by decide⟩

abbrev Expr (n : Nat) := Pattern arity (Fin n)

def lit : Expr n := .node false Fin.elim0
def fork (x y : Expr n) : Expr n := .node true (fun i => if i.val = 0 then x else y)

theorem atom_eta (a : Fin (arity false) → Expr n) : lit = Pattern.node false a := by
  apply congrArg
  funext j
  exact Fin.elim0 j

theorem fork_eta (a : Fin (arity true) → Expr n) :
    fork (a first) (a second) = Pattern.node true a := by
  unfold fork
  apply congrArg
  funext j
  rcases two j with rfl|rfl <;> rfl

/-- Preorder tokens. A zero introduces a unary variable index, 10
    means the constant, and 11 introduces two consecutive children.
    Carrying the suffix avoids appending each subtree at its parent. -/
def put : Expr n → Bits → Bits
  | .hole x, t => false :: (Codec.index n).pack x ++ t
  | .node false _, t => true :: false :: t
  | .node true a, t => true :: true :: put (a first) (put (a second) t)

def pack (p : Expr n) := put p []

theorem put_append (p : Expr n) (s t : Bits) : put p (s ++ t) = put p s ++ t := by
  induction p generalizing s with
  | hole => simp [put]
  | node b a ih =>
    cases b
    · rfl
    · simp [put,ih]

theorem put_pack (p : Expr n) (t : Bits) : put p t = pack p ++ t :=
  put_append p [] t

theorem pack_var (x : Fin n) : pack (.hole x) = false :: (Codec.index n).pack x := by
  simp [pack,put]

theorem pack_lit (a : Fin (arity false) → Expr n) : pack (.node false a) = [true,false] := rfl

theorem pack_fork (a : Fin (arity true) → Expr n) :
    pack (.node true a) = true :: true :: (pack (a first) ++ pack (a second)) := by
  change true :: true :: put (a first) (pack (a second)) = _
  rw [put_pack]

def parse (n : Nat) : Nat → Bits → Option (Expr n × Bits)
  | 0, _ => none
  | _+1, [] => none
  | _+1, false :: s => ((Codec.index n).read s).map fun x => (.hole x.1,x.2)
  | _+1, [true] => none
  | _+1, true :: false :: s => some (lit,s)
  | k+1, true :: true :: s => do
    let (x,u) ← parse n k s
    let (y,t) ← parse n k u
    some (fork x y,t)

theorem parse_sound {k : Nat} {s t : Bits} {p : Expr n}
    (hit : parse n k s = some (p,t)) : s = pack p ++ t := by
  induction k generalizing s t p with
  | zero => contradiction
  | succ k ih =>
    rw [parse.eq_def] at hit
    split at hit
    · contradiction
    · contradiction
    · obtain ⟨⟨i,r⟩,e,h⟩ := Option.map_eq_some'.mp hit
      cases h
      rw [pack_var,((Codec.index n).spec ..).mp e]
      rfl
    · contradiction
    · cases hit; rfl
    · rename_i d u eq
      cases Nat.succ.inj eq
      obtain ⟨⟨x,u⟩,e,h⟩ := Option.bind_eq_some.mp hit
      obtain ⟨⟨y,v⟩,f,j⟩ := Option.bind_eq_some.mp h
      cases j
      rw [ih e,ih f,fork,pack_fork]
      simp

theorem parse_complete (p : Expr n) (t : Bits) {k : Nat} (room : (pack p).length ≤ k) :
    parse n k (pack p ++ t) = some (p,t) := by
  induction p generalizing t k with
  | hole x =>
    rw [pack_var] at room ⊢
    cases k with
    | zero => simp at room
    | succ k => simp [parse,((Codec.index n).spec _ x t).mpr rfl]
  | node b a ih =>
    cases b with
    | false =>
      rw [pack_lit] at room ⊢
      cases k with
      | zero => contradiction
      | succ => simp [parse,atom_eta a]
    | true =>
      rw [pack_fork] at room ⊢
      simp only [List.length_cons,List.length_append] at room
      cases k with
      | zero => omega
      | succ k =>
        have left := ih first (pack (a second) ++ t) (k := k) (by omega)
        have right := ih second t (k := k) (by omega)
        rw [List.cons_append,List.cons_append,List.append_assoc,parse]
        exact Option.bind_eq_some.mpr ⟨(_, _),left,Option.bind_eq_some.mpr
          ⟨(_, _),right,by simp only [fork_eta]⟩⟩

def term (n : Nat) : Codec (Expr n) where
  pack := pack
  read s := parse n s.length s
  spec s v t := by
    refine ⟨parse_sound,?_⟩
    rintro rfl
    exact parse_complete _ _ (by simp)

end JCA.BinaryInput
