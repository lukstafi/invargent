import InvarGenT.Shared.Evaluate

namespace InvarGenT.Runtime.Shared
namespace Run

theorem staged_unique {V : Type} {h : Heap V} {δ : Store V} {calls : Calls V}
    {ext : External} {n i v} (width : 6 ≤ n)
    (contract : ContractAt .shared weak ext h calls) (only : staged.family.Exclusive h)
    (trace : Eval h calls δ (staged.program n (numeral i)) v) :
    ∃ fields, h v = .block staged.family.ctor fields ∧
      h (fields ⟨0,Nat.zero_lt_succ 0⟩) = .integer (-5) := by
  have models : Models (HasAt .shared weak ext h) δ emptyEnv := fun _ _ bad => bad.elim
  have first : staged.fixed n (n,1) := ⟨rfl,width,by unfold OpeningClosure.stagedDomain; omega⟩
  have all : ∀ k, staged.fixed n k →
      Judgment weak .shared false emptyEnv (staged.program n (numeral i)) (staged.family.ty k) := by
    rintro ⟨_,k⟩ ⟨eq,domain⟩
    simp only at eq
    subst n
    exact staged_program weak emptyEnv domain (numeral_typed _)
  have accurate : AccurateAt .shared weak ext h := fun _ _ _ => trivial
  obtain ⟨fields,r,node,num,common⟩ :=
    staged.family.terminating accurate contract models all ⟨_,first⟩ only trace
  have eq := excludes width (staged.family.licensed_common first (schedule width) common)
  exact ⟨fields,node,eq ▸ num⟩

end Run
end InvarGenT.Runtime.Shared

namespace InvarGenT.Runtime.Shared.Run

theorem exclusive (d : Run) : d.family.Exclusive d.heap := by
  intro v k fields eq a j ret
  cases v with
  | nat i => cases i <;> cases eq <;> cases ret
  | packet => cases eq; rfl
  | _ => contradiction

theorem evaluation_iff {n i r} (width : 6 ≤ n) :
    staged.family.Returns staged.heap noCalls store (staged.program n (numeral i)) r ↔
      r = -5 := by
  constructor
  · rintro ⟨v,fields,run,shape,number⟩
    have contract : ContractAt .shared weak noExt staged.heap noCalls :=
      fun _ _ _ _ _ bad => bad.elim
    obtain ⟨fs,node,value⟩ := staged_unique width contract (exclusive _) run
    rw [node] at shape
    cases shape
    exact Node.integer.inj (number.symm.trans value)
  · rintro rfl
    exact ⟨_,fun _ => Addr.num (-5),staged_execution n i,rfl,rfl⟩

end InvarGenT.Runtime.Shared.Run
