import InvarGenT.Linear.Compile

namespace InvarGenT.Linear.Presburger
open Indexed

/-- A variable-free term may use every operation of the signature. -/
def constant : Indexed.Num → Bool
  | .lit _ | .const _ => true
  | .var _ => false
  | .app _ a b => constant a && constant b

/-- Allow addition, subtraction, min and max everywhere. For products
    require a variable-free factor. Normalization sometimes does better. -/
def linear : Indexed.Num → Bool
  | .lit _ | .const _ | .var _ => true
  | .app op a b => linear a && linear b &&
      (if (op : Indexed.Op) = .mul then constant a || constant b else true)

def eligible : Atom → Bool
  | .eq l r | .le l r => linear l && linear r

def supported : Indexed.F → Bool
  | .top => true
  | .atom a => eligible a
  | .and p q => supported p && supported q
  | .imp ps q => ps.all eligible && supported q
  | .ex _ p | .satEx _ p | .all _ p => supported p

private theorem pair_total {a b : Option QF} (f : QF → QF → QF)
    (x : ∃ p, a = some p) (y : ∃ q, b = some q) : ∃ p, pair f a b = some p := by
  obtain ⟨_,rfl⟩ := x
  obtain ⟨_,rfl⟩ := y
  exact ⟨_,rfl⟩

private theorem empty_scale (r : Row) (m : Int) (h : r.terms = []) :
    (r.scale m).terms = [] := by
  unfold Row.scale
  split <;> simp [Row.lit,Row.scaleTerms,h]

private theorem op_total (op : Indexed.Op) (l r : Bool) (a b : Row)
    (ha : l → a.terms = []) (hb : r → b.terms = [])
    (safe : (if op = .mul then l || r else true) = true)
    (k : Continuation) (hk : ∀ t, ((l && r) → t.terms = []) → ∃ p, k t = some p) :
    ∃ p, applyOp op a b k = some p := by
  cases op with
  | min =>
    exact pair_total _ (hk _ (fun h => ha (Bool.and_eq_true _ _ |>.mp h).1))
      (hk _ (fun h => hb (Bool.and_eq_true _ _ |>.mp h).2))
  | max =>
    exact pair_total _ (hk _ (fun h => hb (Bool.and_eq_true _ _ |>.mp h).2))
      (hk _ (fun h => ha (Bool.and_eq_true _ _ |>.mp h).1))
  | add | sub =>
    first
    | apply hk (a.add b)
    | apply hk (a.sub b)
    intro h
    obtain ⟨u,v⟩ := Bool.and_eq_true _ _ |>.mp h
    simp [Row.add,Row.sub,ha u,hb v,Row.merge,empty_scale b _ (hb v)]
  | mul =>
    simp only [applyOp,operation]
    split
    · exact hk _ (fun h => empty_scale _ _ (hb (Bool.and_eq_true _ _ |>.mp h).2))
    split
    · exact hk _ (fun h => empty_scale _ _ (ha (Bool.and_eq_true _ _ |>.mp h).1))
    · rename_i x y
      simp at safe
      exact (safe.elim (fun u => x (List.isEmpty_iff.mpr (ha u)))
        (fun v => y (List.isEmpty_iff.mpr (hb v)))).elim

private theorem term_total (t : Indexed.Num) (h : linear t) (k : Continuation)
    (hk : ∀ r, (constant t → r.terms = []) → ∃ p, k r = some p) :
    ∃ p, term t k = some p := by
  induction t generalizing k with
  | var x => exact hk (Row.var x) (by simp [constant])
  | lit n => exact hk (Row.lit n) (fun _ => rfl)
  | const _ => exact hk (Row.lit 0) (fun _ => rfl)
  | app op a b ih jh =>
    simp only [linear,Bool.and_eq_true] at h
    rw [term]
    apply ih h.1.1
    intro u hu
    apply jh h.1.2
    intro v hv
    exact op_total op _ _ u v hu hv h.2 k hk

private theorem atom_total {a : Atom} (h : eligible a) : ∃ q, atom a = some q := by
  cases a with
  | le l r | eq l r =>
    obtain ⟨x,y⟩ := Bool.and_eq_true _ _ |>.mp h
    rw [atom]
    apply term_total l x
    intro _ _
    apply term_total r y
    exact fun _ _ => ⟨_,rfl⟩

private theorem premises_total {as : List Atom} (h : as.all eligible) :
    ∃ q, premises as = some q := by
  induction as with
  | nil => exact ⟨_,rfl⟩
  | cons a as ih =>
    obtain ⟨x,y⟩ := Bool.and_eq_true _ _ |>.mp h
    exact pair_total _ (atom_total x) (ih y)

theorem compile_total {f : Indexed.F} (h : supported f) : ∃ q, compile f = some q := by
  induction f with
  | top => exact ⟨_,rfl⟩
  | atom => exact atom_total h
  | and p q ih jh =>
    obtain ⟨x,y⟩ := Bool.and_eq_true _ _ |>.mp h
    exact pair_total _ (ih x) (jh y)
  | imp ps q ih =>
    obtain ⟨x,y⟩ := Bool.and_eq_true _ _ |>.mp h
    exact pair_total _ (premises_total x) (ih y)
  | all xs p ih | ex xs p ih | satEx xs p ih =>
    obtain ⟨q,e⟩ := ih h
    rw [compile,e]
    exact ⟨_,rfl⟩

end InvarGenT.Linear.Presburger
