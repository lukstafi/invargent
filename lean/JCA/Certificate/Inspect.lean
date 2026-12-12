import JCA.Certificate.Pointers
import JCA.Certificate.Generators

namespace JCA.Certificate
open Pattern
variable {S : Type} {rank : S → Nat} {n : Nat} {η : Inputs rank n}
    {P D C : Constraint rank (Fin n)} {ps : List (Pivot rank (Fin n))}

theorem shallow_next {a : Pivot rank (Fin n)} {L : Nat} (w : a.InSystem P)
    (active : Holds P η) (shallow : Shallow P η L) :
    Shallow (P.map (Eqn.map a.bind)) η L := by
  intro f mf
  obtain ⟨e,mem,rfl⟩ := List.mem_map.mp mf
  simp only [Eqn.map,eval_sub,Pivot.preserves w active]
  exact shallow e mem

def Satisfies (f : Term rank n → Term rank n) (θ : Inputs rank n)
    (D : Constraint rank (Fin n)) :=
  ∀ e ∈ D, (f e.lhs).eval θ = (f e.rhs).eval θ

/-- At every stage h is the raw pointer table for the current substitution
    σ. Assignments to the rebuilt terms need only follow the raw pointers.
    Their values need not coincide with the old witness. -/
theorem inspections {L : Nat} {σ h : Bodies rank n}
    (run : Run P ps) (active : Holds P η) (shallow : Shallow P η L)
    (source : D.map (Eqn.map σ) = P) (ptr : Pointers σ h) :
    ∃ M h', M.length ≤ ps.length * (2*L) ∧
      Pointers (fun i => (σ i).sub (compose ps)) h' ∧
      ∀ f θ, Preserves M f → Satisfies f θ D → Follows f θ h → Follows f θ h' := by
  induction run generalizing σ h with
  | done =>
    refine ⟨[],h,Nat.zero_le _,?_,fun _ _ _ _ follow => follow⟩
    simpa only [compose,sub_id] using ptr
  | @step P a ps found rest ih =>
    let σ' : Bodies rank n := fun i => (σ i).sub a.bind
    have src : D.map (Eqn.map σ') = P.map (Eqn.map a.bind) := by
      rw [← source,List.map_map]
      simp only [Function.comp_def,Eqn.map,sub_sub,σ']
      rfl
    have bound := shallow_next found active shallow
    have sat := Pivot.next found active
    obtain ⟨e,mem,w⟩ := found
    have len := Nat.le_trans (Nat.le_of_lt (Walk.short w η)) (shallow e mem)
    have absent := Walk.absent w (active e mem)
    rw [← source] at mem
    obtain ⟨b,mb,rfl⟩ := List.mem_map.mp mem
    obtain ⟨M,t,l,ready,reads,force⟩ := inspect ptr w
      (l := b.lhs) (r := b.rhs) rfl rfl
    have update := advance (a := a) ptr ready reads absent
    obtain ⟨N,k,m,final,tail⟩ := ih sat bound src update
    refine ⟨M ++ N,k,?_,?_,?_⟩
    · rw [List.length_append,List.length_cons,Nat.succ_mul]
      omega
    · simpa only [σ',sub_sub,compose] using final
    · intro f θ kept holds follow
      have first := kept.smaller (M := M) (fun _ h => List.mem_append_left _ h)
      have second := kept.smaller (M := N) (fun _ h => List.mem_append_right _ h)
      exact tail f θ second holds
        (redirect_follows first follow (force f θ first follow (holds b mb)))

theorem inspected {L : Nat} (run : Run P ps) (active : Holds P η)
    (shallow : Shallow P η L) :
    ∃ M h, M.length ≤ ps.length * (2*L) ∧ Pointers (compose ps) h ∧
      ∀ f θ, Preserves M f → Satisfies f θ P → Follows f θ h := by
  have start : P.map (Eqn.map hole) = P := by
    have eq : Eqn.map (rank := rank) (X := Fin n) hole = id := by
      funext e; simp [Eqn.map]
    rw [eq,List.map_id]
  obtain ⟨M,h,len,ptr,replay⟩ := inspections run active shallow start Pointers.initial
  exact ⟨M,h,len,ptr,fun f θ kept holds =>
    replay _ _ kept holds (fun i => by rw [kept.hole,Pattern.eval])⟩

end JCA.Certificate

namespace JCA.Certificate
open Pattern
variable {S : Type} {rank : S → Nat} {n : Nat} {η : Inputs rank n}
    {P D C : Constraint rank (Fin n)} {ps : List (Pivot rank (Fin n))}
    {μ h : Bodies rank n} {M : List (Term rank n)}

namespace Rebuild

variable (R : Rebuild μ M)

theorem preserves : Preserves M R.change := ⟨R.hole,R.node⟩

theorem rightHand (ptr : Pointers μ h) (x : Fin n) :
    (R.change (h x)).sub R.ν = R.ν x := by
  rw [R.eval,ptr.reads,R.inputs]

/-- A raw pointer to a constructor decreases size at every input
    dependency. A raw alias ends immediately at a rigid letter. -/
theorem determined (ptr : Pointers μ h) (original : ∀ x, (μ x).eval η = η x)
    (θ : Inputs rank n) (follows : Follows R.change θ h) (x : Fin n) :
    (R.ν x).eval θ = θ x := by
  have answer := R.rightHand ptr x
  have value := follows x
  cases eq : h x with
  | hole y =>
    have free := ptr.ready x y eq
    rw [eq,R.hole,sub,R.inputs,free,R.rigid] at answer
    rw [eq,R.hole,Pattern.eval] at value
    rw [← answer,Pattern.eval,value]
  | node g args =>
    have old : Pattern.eval η (Pattern.node g args) = η x := by
      have e := congrArg (Pattern.eval η) (ptr.reads x)
      rw [eq,eval_sub,funext original,original] at e
      exact e
    rw [← answer,eval_sub]
    apply Eq.trans _ value.symm
    apply congr_eval
    intro y occ
    have inNode := R.scope occ
    rw [eq] at inNode
    obtain ⟨i,member⟩ := inNode
    have small : (η y).nodes < (η x).nodes := by
      rw [← old,Pattern.eval]
      exact Nat.lt_of_le_of_lt (occurs_size member η)
        (Tree.smaller (g := g) (fun j => (args j).eval η) i)
    exact determined ptr original θ follows y
termination_by (η x).nodes

theorem satisfied (h : Unifies P μ) (θ : Inputs rank n) :
    Satisfies R.change (fun i => (R.ν i).eval θ) P := by
  intro e mem
  rw [← eval_sub,← eval_sub,R.eval,R.eval,h e mem]

theorem transfer (ptr : Pointers μ h) (original : ∀ x, (μ x).eval η = η x)
    (hC : Unifies C μ) (θ : Inputs rank n) (follows : Follows R.change θ h) :
    Satisfies R.change θ C := by
  have holds := R.satisfied hC θ
  rw [funext (R.determined ptr original θ follows)] at holds
  exact holds

end Rebuild
end JCA.Certificate
