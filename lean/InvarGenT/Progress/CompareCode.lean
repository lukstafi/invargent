import InvarGenT.Progress.Keys

namespace InvarGenT.Progress.Automatic
open Screen

/-- Compare closures by erased syntax. Indexed functions may call
    recursive names but never contain a nested letRec. -/
def code : Expr → Expr → Bool
  | .var x => fun
    | .var y => x == y
    | _ => false
  | .lit m => fun
    | .lit n => m == n
    | _ => false
  | .reject => fun
    | .reject => true
    | _ => false
  | .scale k a => fun
    | .scale k' a' => k == k' && code a a'
    | _ => false
  | .add a b => fun
    | .add a' b' => code a a' && code b b'
    | _ => false
  | .app a b => fun
    | .app a' b' => code a a' && code b b'
    | _ => false
  | .assertLe a b e => fun
    | .assertLe a' b' e' => code a a' && code b b' && code e e'
    | _ => false
  | .assertEq a b e => fun
    | .assertEq a' b' e' => code a a' && code b b' && code e e'
    | _ => false
  | .letIn p a b => fun
    | .letIn p' a' b' => pat p p' && code a a' && code b b'
    | _ => false
  | .ctor k args => fun
    | .ctor j rest =>
      if h : k.arity = j.arity then everyArm fun i => code (args i) (rest (Fin.cast h i))
      else false
    | _ => false
  | .abs (n := n) p m l r e => fun
    | .abs (n := n') p' m' l' r' e' =>
      if h : n = n' then everyArm fun i =>
        let j := Fin.cast h i
        pat (p i) (p' j) && code (e i) (e' j) &&
          if hn : m i = m' j then everyArm fun k =>
            code (l i k) (l' j (Fin.cast hn k)) && code (r i k) (r' j (Fin.cast hn k))
          else false
      else false
    | _ => false
  | .letRec .. => fun _ => false

variable {s : Scope}

theorem code_eq {e f} (he : s.admits e) (hf : s.admits f) (ok : code e f)
    (sep : Separates s) : e = f := by
  induction e generalizing f with
  | reject => cases f <;> simp only [code] at ok <;> first | rfl | contradiction
  | var | lit =>
    cases f <;> simp only [code] at ok <;> try contradiction
    rw [beq_iff_eq] at ok
    rw [ok]
  | scale _ _ ih =>
    cases f <;> simp only [code] at ok <;> try contradiction
    rw [Bool.and_eq_true,beq_iff_eq] at ok
    rename_i _ a'
    rw [ok.1,ih (f := a') he hf ok.2]
  | app _ _ l r | add _ _ l r =>
    cases f <;> simp only [code] at ok <;> try contradiction
    obtain ⟨a,b⟩ := (Bool.and_eq_true ..).mp ok
    rw [l he.1 hf.1 a,r he.2 hf.2 b]
  | assertLe _ _ _ a b c | assertEq _ _ _ a b c =>
    cases f <;> simp only [code] at ok <;> try contradiction
    simp only [Bool.and_eq_true] at ok
    rw [a he.1 hf.1 ok.1.1,b he.2.1 hf.2.1 ok.1.2,c he.2.2 hf.2.2 ok.2]
  | letIn _ _ _ a b =>
    cases f <;> simp only [code] at ok <;> try contradiction
    simp only [Bool.and_eq_true] at ok
    rw [pat_eq sep he.1 hf.1 ok.1.1,a he.2.1 hf.2.1 ok.1.2,b he.2.2 hf.2.2 ok.2]
  | letRec => simp [code] at ok
  | ctor k args ih =>
    cases f <;> simp only [code] at ok <;> try contradiction
    split at ok
    · rename_i j fields eq
      have same := sep he.1 hf.1 eq
      subst j
      exact congrArg (Expr.ctor k) (funext fun i =>
        ih i (he.2 i) (hf.2 i) (every_iff.mp ok i))
    · contradiction
  | @abs n p m l r e il ir ie =>
    cases f <;> simp only [code] at ok <;> try contradiction
    rename_i n' p' m' l' r' e'
    split at ok
    · rename_i eq
      subst n'
      simp only [Fin.cast_refl,id_eq,every_iff,Bool.and_eq_true] at ok
      have counts : m = m' := by
        funext i
        have h := (ok i).2
        split at h
        · assumption
        · contradiction
      subst m'
      simp only [dif_pos trivial,dif_pos rfl,Fin.cast_refl,id_eq,every_iff,Bool.and_eq_true] at ok
      have ps : p = p' := funext fun i =>
        pat_eq sep (he.2 i).1 (hf.2 i).1 (ok i).1.1
      have es : e = e' := funext fun i =>
        ie i (he.2 i).2.2.2 (hf.2 i).2.2.2 (ok i).1.2
      have ls : l = l' := funext fun i => funext fun k =>
        il i k ((he.2 i).2.1 k) ((hf.2 i).2.1 k) ((ok i).2 k).1
      have rs : r = r' := funext fun i => funext fun k =>
        ir i k ((he.2 i).2.2.1 k) ((hf.2 i).2.2.1 k) ((ok i).2 k).2
      rw [ps,es,ls,rs]
    · contradiction

end InvarGenT.Progress.Automatic
