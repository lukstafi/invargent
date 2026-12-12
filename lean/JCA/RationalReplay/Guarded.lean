import JCA.RationalReplay.Spec
import JCA.RationalMGU.Written

namespace JCA.RationalReplay
variable {S X I : Type} {rank : S → Nat}

def Pin.sub (p : Pin rank X) (σ : X → Pattern rank I) : Pin rank I :=
  ⟨p.head,fun j => (p.args j).sub σ⟩

theorem Pin.val_sub (p : Pin rank X) (σ : X → Pattern rank I) (z : I → Rational.Tree rank) :
    (p.sub σ).val z = p.val (fun x => Rational.eval z (σ x)) := by
  simp only [sub,val,Rational.eval_sub]

/-- Agreement of solutions is a bisimulation once closed under all finite contexts. -/
theorem guarded_unique (rhs : I → Pin rank I) {z z' : I → Rational.Tree rank}
    (h : ∀ i, z i = (rhs i).val z) (h' : ∀ i, z' i = (rhs i).val z') : z = z' := by
  let R := fun a b => ∃ t, a = Rational.eval z t ∧ b = Rational.eval z' t
  funext i
  apply Rational.Tree.bisim R _ ⟨.hole i,rfl,rfl⟩
  rintro _ _ ⟨t,rfl,rfl⟩
  cases t with
  | hole j =>
    exact ⟨_,_,_,h j,h' j,fun k => ⟨(rhs j).args k,rfl,rfl⟩⟩
  | node f args =>
    exact ⟨f,fun k => Rational.eval z (args k),fun k => Rational.eval z' (args k),
      rfl,rfl,fun k => ⟨args k,rfl,rfl⟩⟩

open Rational.Closure in
/-- The graph needs one state per written subterm and variable. A variable
    state copies the root constructor of its right hand side. -/
theorem guarded_exists (is : List I) (all : ∀ i, i ∈ is) (rhs : I → Pin rank I) :
    ∃ z, ∀ i, z i = (rhs i).val z := by
  let E : Constraint rank I := is.map fun i => ⟨.hole i,(rhs i).term⟩
  let V := {t // t ∈ written E is}
  let unfoldHead : Pattern rank I → Pin rank I
    | .hole i => rhs i
    | .node f args => ⟨f,args⟩
  have mem (t : V) : (unfoldHead t.val).term ∈ written E is := by
    obtain ⟨p,h⟩ := t
    cases p with
    | hole i =>
      have m : ⟨.hole i,(rhs i).term⟩ ∈ E := List.mem_map.mpr ⟨i,all i,rfl⟩
      exact (sides E is m).2
    | node f args => exact h
  let δ : V → Σ f, Fin (rank f) → V :=
    fun t => ⟨(unfoldHead t.val).head,fun j => ⟨_,child E is (mem t) j⟩⟩
  let T := Rational.Tree.coiter δ (written E is).attach (List.mem_attach _)
  let z := fun i => T ⟨.hole i,variable_mem E is (all i)⟩
  have read (p : Pattern rank I) (hp : p ∈ written E is) :
      T ⟨p,hp⟩ = Rational.eval z p := by
    induction p with
    | hole i => rfl
    | node f args ih =>
      unfold T
      rw [Rational.Tree.unfold_coiter]
      exact congrArg (Rational.Tree.node f) (funext fun j => ih j (child E is hp j))
  refine ⟨z,fun i => ?_⟩
  unfold z T
  rw [Rational.Tree.unfold_coiter]
  exact congrArg (Rational.Tree.node (rhs i).head) (funext fun j =>
    read _ (child E is (mem ⟨.hole i,variable_mem E is (all i)⟩) j))

end JCA.RationalReplay
