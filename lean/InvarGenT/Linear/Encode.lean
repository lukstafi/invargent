import InvarGenT.Linear.Eliminate

namespace InvarGenT.Linear
open Indexed Symbolic.SortModel

def operation (op : Indexed.Op) (a b : Row) : Option Row :=
  match op with
  | .add => some (a.add b)
  | .sub => some (a.sub b)
  | .mul =>
    if a.terms.isEmpty then some (b.scale a.constant)
    else if b.terms.isEmpty then some (a.scale b.constant) else none
  | _ => none

theorem operation_sound {op : Indexed.Op} {a b r : Row} (h : operation op a b = some r)
    (ρ : Val) : r.eval ρ = integers.op op (a.eval ρ) (b.eval ρ) := by
  cases op with
  | add => cases h; exact Row.eval_add ρ a b
  | sub => cases h; exact Row.eval_sub ρ a b
  | mul =>
    change _ = a.eval ρ * b.eval ρ
    rw [operation] at h
    split at h
    · rename_i ha; cases h
      simp [Row.eval_scale,show a.eval ρ = a.constant by simp [Row.eval,List.isEmpty_iff.mp ha,Row.dot]]
    split at h
    · rename_i hb; cases h
      simp [Row.eval_scale,show b.eval ρ = b.constant by
        simp [Row.eval,List.isEmpty_iff.mp hb,Row.dot],Int.mul_comm]
    · contradiction
  | _ => contradiction

def encode : Indexed.Num → Option Row
  | .lit n => some (Row.lit n)
  | .const _ => some (Row.lit 0)
  | .var x => some (Row.var x)
  | .app op a b =>
    match encode a, encode b with
    | some x, some y => operation op x y
    | _,_ => none

theorem encode_sound {t : Indexed.Num} {r : Row} (h : encode t = some r) (ρ : Val) :
    r.eval ρ = val ρ t := by
  induction t generalizing r with
  | lit => cases h; exact Row.eval_lit ..
  | const => cases h; exact Row.eval_lit ..
  | var => cases h; exact Row.eval_var ..
  | app f a b ih jh =>
    rw [encode] at h
    split at h
    · rename_i x y ax by'
      rw [operation_sound h,ih ax,jh by']
      rfl
    · contradiction

def bounds : Atom → Option Rows
  | .le l r =>
    match encode l, encode r with
    | some a,some b => some [b.sub a]
    | _,_ => none
  | .eq l r =>
    match encode l, encode r with
    | some a,some b => some [b.sub a,a.sub b]
    | _,_ => none

theorem bounds_iff {t : Atom} {rs : Rows} (h : bounds t = some rs) (ρ : Val) :
    Satisfies ρ rs ↔ holds ρ t := by
  cases t with
  | le l r | eq l r =>
    rw [bounds] at h
    split at h
    · rename_i a b la rb
      cases h
      simp [Satisfies,Row.Holds,encode_sound la,encode_sound rb]
      first
      | change (_ ∧ _) ↔ val ρ l = val ρ r; omega
      | change _ ↔ val ρ l ≤ val ρ r; omega
    · contradiction

/-- Unknown premises may be dropped. Every retained bound must be a
    consequence of a known premise. -/
def collect (ps : List Atom) := ps.flatMap fun a => (bounds a).getD []

theorem collect_holds {ρ : Val} {ps : List Atom} (h : allHold ρ ps) :
    Satisfies ρ (collect ps) := by
  intro r m
  obtain ⟨a,am,rm⟩ := List.mem_flatMap.mp m
  cases eq : bounds a with
  | some rs => exact (bounds_iff eq ρ).mpr (h _ am) _ (by simpa [eq] using rm)
  | none => simp [eq] at rm

def proveAtom (rs : Rows) (a : Atom) :=
  match bounds a with
  | some bs => bs.all (proveRow rs)
  | none => refute 64 32 rs

theorem proveAtom_sound {ρ : Val} {rs : Rows} {a : Atom} (proof : proveAtom rs a)
    (ok : Satisfies ρ rs) : holds ρ a := by
  unfold proveAtom at proof
  split at proof
  · rename_i bs eq
    exact (bounds_iff eq ρ).mp (fun _ m => proveRow_sound (List.all_eq_true.mp proof _ m) ok)
  · exact (refute_sound proof ok).elim

end InvarGenT.Linear
