import InvarGenT.Linear.CompileTerm
import InvarGenT.Linear.Quantify

namespace InvarGenT.Linear.Presburger
open Indexed Symbolic

def atom : Atom → Option QF
  | .le l r => term l fun a => term r fun b => some (.check (b.sub a))
  | .eq l r => term l fun a => term r fun b =>
      some (.both (.check (b.sub a)) (.check (a.sub b)))

theorem atom_iff {a : Atom} {q : QF} (h : atom a = some q) (ρ : Val) :
    q.eval ρ ↔ holds ρ a := by
  cases a with
  | le l r =>
    apply term_iff (ρ := ρ) l (P := fun n => n ≤ val ρ r) _ _ h
    intro u p t
    apply term_iff r (P := fun n => u.eval ρ ≤ n) _ _ t
    intro v q e
    cases e
    simp; omega
  | eq l r =>
    apply term_iff (ρ := ρ) l (P := fun n => n = val ρ r) _ _ h
    intro u p t
    apply term_iff r (P := fun n => u.eval ρ = n) _ _ t
    intro v q e
    cases e
    simp; omega

def premises : List Atom → Option QF
  | [] => some (.bool true)
  | a :: xs => pair .both (atom a) (premises xs)

theorem premises_iff {as : List Atom} {q : QF} (h : premises as = some q) (ρ : Val) :
    q.eval ρ ↔ allHold ρ as := by
  induction as generalizing q with
  | nil => cases h; simp [QF.eval,allHold]
  | cons a as ih =>
    obtain ⟨p,q,l,r,rfl⟩ := pair_some h
    rw [QF.eval_both,allHold,List.forall_mem_cons]
    exact and_congr (atom_iff l ρ) (ih r)

def compile : Indexed.F → Option QF
  | .top => some (.bool true)
  | .atom a => atom a
  | .and p q => pair .both (compile p) (compile q)
  | .imp ps q => pair (fun p q => p.neg.either q) (premises ps) (compile q)
  | .ex xs p | .satEx xs p => (compile p).map (.someValues xs)
  | .all xs p => (compile p).map (.allValues xs)

theorem compile_iff {f : Indexed.F} {q : QF} (h : compile f = some q) (ρ : Val) :
    q.eval ρ ↔ Indexed.valid ρ f := by
  induction f generalizing q ρ with
  | top => cases h; exact iff_of_true rfl trivial
  | atom a => exact atom_iff h ρ
  | and p q ih jh =>
    obtain ⟨p',q',l,r,rfl⟩ := pair_some h
    rw [QF.eval_both]
    exact and_congr (ih l ρ) (jh r ρ)
  | imp ps q ih =>
    obtain ⟨p',q',l,r,rfl⟩ := pair_some h
    rw [QF.eval_either,QF.eval_neg,premises_iff l,ih r]
    exact Classical.or_iff_not_imp_left.trans (by rw [Classical.not_not]; rfl)
  | ex xs p ih =>
    obtain ⟨p',hp,rfl⟩ := Option.map_eq_some.mp h
    rw [QF.someValues_iff]
    exact exists_congr (fun τ => ih hp _)
  | all xs p ih =>
    obtain ⟨p',hp,rfl⟩ := Option.map_eq_some.mp h
    rw [QF.allValues_iff]
    exact forall_congr' (fun τ => ih hp _)
  | satEx xs p ih =>
    obtain ⟨p',hp,rfl⟩ := Option.map_eq_some.mp h
    rw [QF.someValues_iff]
    constructor
    · rintro ⟨τ,hτ⟩
      exact ⟨(),τ,(ih hp _).mp hτ⟩
    · rintro ⟨w,τ,hτ⟩
      cases w
      exact ⟨τ,(ih hp _).mpr hτ⟩

end InvarGenT.Linear.Presburger
