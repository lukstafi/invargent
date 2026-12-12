import JCA.RigidBits.Reduction
import JCA.RigidBits.Congruence

namespace JCA.RigidBits
open DAG Chains
open RigidCode (Instance)

abbrev Witness := Data Unit × Data Unit
def cert := ground.prod ground
def subst (w : Witness) (b : Bool) := if b then w.2 else w.1

def validate (I : Instance) (w : Witness) :=
  [false,true].all fun i =>
    Congruence.check (I.rules i) (value (subst w) (I.lhs i)) (value (subst w) (I.rhs i))

theorem validates (I : Instance) (w : Witness) :
    validate I w = true ↔ I.Solves (subst w) := by
  simp [validate,System.Solves,Congruence.check_iff,Bool.forall_bool]

theorem exists_valid (I : Instance) :
    (∃ w, validate I w = true) ↔ RigidCode.Yes I := by
  constructor
  · rintro ⟨w,h⟩
    exact ⟨_,(validates I w).mp h⟩
  · rintro ⟨d,h⟩
    refine ⟨(d false,d true),(validates ..).mpr ?_⟩
    have eq : subst (d false,d true) = d := by funext i; cases i <;> rfl
    rwa [eq]

/-- Both bit streams must parse exactly. A witness contains just
    two ground terms, in variable order. -/
def verify (s t : Bits) : Bool :=
  match decode s, cert.exactly t with
  | some I, some w => validate I w
  | _, _ => false

theorem verify_iff (s t : Bits) :
    verify s t = true ↔ ∃ I w, decode s = some I ∧ t = cert.pack w ∧ I.Solves (subst w) := by
  constructor
  · rw [verify]
    split
    · rename_i I w a b
      exact fun h => ⟨I,w,a,(cert.exactly_iff ..).mp b,(validates ..).mp h⟩
    · intro; contradiction
  · rintro ⟨I,w,h,rfl,ok⟩
    rw [verify,h,(cert.exactly_iff _ w).mpr rfl]
    exact (validates ..).mpr ok

theorem witnessed (s : Bits) : (∃ t, verify s t = true) ↔ Yes s := by
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨I,w,hit,_,ok⟩ := (verify_iff ..).mp h
    exact ⟨I,hit,_,ok⟩
  · rintro ⟨I,hit,yes⟩
    obtain ⟨w,ok⟩ := (exists_valid I).mpr yes
    exact ⟨cert.pack w,(verify_iff ..).mpr ⟨I,w,hit,rfl,(validates ..).mp ok⟩⟩

theorem self_witnessed (p : Turing.Diagonal.Program) :
    (∃ t, verify (reduce p) t = true) ↔ p.Self :=
  (witnessed _).trans (reduction p)

end JCA.RigidBits
