import InvarGenT.Lattice.Bits

namespace InvarGenT.Lattice
open Symbolic SortModel

def vectors (k : Nat) : List (BitVec k) := List.ofFn BitVec.ofFin

theorem vectors_length (d : Nat) : (vectors d).length = 2 ^ d := by
  simp [vectors]

theorem vectors_nodup (d : Nat) : (vectors d).Nodup := by
  rw [vectors, List.Nodup, List.pairwise_iff_getElem]
  intro i j hi hj hlt eq
  simp only [List.getElem_ofFn] at eq
  have hFin := congrArg BitVec.toFin eq
  simp only [BitVec.toFin_ofFin] at hFin
  have hVal := congrArg Fin.val hFin
  simp only at hVal
  omega

theorem covered {k : Nat} (u : BitVec k) : u ∈ vectors k :=
  List.mem_ofFn.mpr ⟨u.toFin,rfl⟩

namespace Order
variable (p : Order)

def worlds : List p.World :=
  ((vectors p.k).filter (fun u => decide (p.Up u))).attachWith p.Up
    (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2)

theorem covers (w : p.World) : w ∈ p.worlds := by
  rw [worlds,List.mem_attachWith,List.mem_filter]
  exact ⟨covered _,decide_eq_true w.property⟩

abbrev Formula := Form p.model.language
abbrev Expr := Term p.model
abbrev Atom := Test p.model

def test (w : p.World) (ρ : Values p.model.language) : p.Atom → Bool
  | .eq l r => decide (l.eval w ρ = r.eval w ρ)
  | .le l r =>
    let x : BitVec (p.k+1) := l.eval w ρ
    let y : BitVec (p.k+1) := r.eval w ρ
    decide (x ||| y = y)

def finite : Finite p.model.language where
  worlds := p.worlds
  cover := p.covers
  values _ := vectors (p.k+1)
  full _ := covered
  test := p.test
  correct _ _ a := by
    cases a <;> exact decide_eq_true_iff

def accept (f : p.Formula) := check p.model.constants p.finite.solve f

theorem accept_iff (f : p.Formula) :
    p.accept f ↔ Safe [] f ∧ ∀ w ρ, f.Holds w ρ :=
  p.finite.check_iff _ p.empty _

theorem valid {f : p.Formula} (ok : p.accept f) : ∀ w ρ, f.Holds w ρ :=
  ((p.accept_iff f).mp ok).2

theorem invalid {f : p.Formula} (safe : fresh [] f) (no : p.accept f = false) :
    ¬ ∀ w ρ, f.Holds w ρ :=
  fun h => Bool.noConfusion (no.symm.trans
    ((p.accept_iff f).mpr ⟨(fresh_iff _ _).mp safe,h⟩))

end Order
end InvarGenT.Lattice
