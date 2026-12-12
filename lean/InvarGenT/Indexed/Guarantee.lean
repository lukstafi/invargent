import InvarGenT.Indexed.Execute

namespace InvarGenT.Indexed.Append
open Symbolic SortModel Runtime

theorem independent (G : Globals) :
    (append (add n m)).obligation [0] G = (append (add n m)).obligation [0] [] := by
  rfl

theorem verified_append (G : Globals) : (append (add n m)).check Linear.solve 0 [0] G := by
  unfold Definition.check
  rw [independent]
  decide

theorem any_client (a b : Int) : (job a b).check Linear.solve 0 := by
  unfold Job.check
  rw [show (job a b).signature = signature from rfl,inferred]
  rw [show (job a b).defs = [append (add n m)] from rfl,validate,verified_append,Bool.true_and,validate]
  · let x := num a
    let y := num b
    let z := add x y
    change run Linear.solve 0 (.and
      (.and (.and .top (.and (eqn x x) (.and (eqn y y) (eqn z z)))) (.and .top (eqn x x)))
      (.and .top (eqn y y))) = true
    have same (u : Num) : SortModel.clean (M := integers) (eqn u u) = .top := by
      simp [eqn,SortModel.clean,simple]
    simp only [run,diagnose,prepare,simplify,SortModel.clean,same,both]
    rfl

variable (xs ys : List Int)

def application := job xs.length ys.length

theorem safe {η e} (reached : Reaches (heap xs ys) effects (start xs ys)
    (application xs ys).program η e) :
    ¬ Failure ext (invariant [0]) (heap xs ys) effects η e :=
  (application xs ys).safe Linear.trusted (any_client _ _) (covered xs ys)
    (clean xs ys _) (inputs xs ys _) reached

theorem length_guarantee {v} (run' : Eval (heap xs ys) effects (start xs ys)
    (application xs ys).program v) :
    Has (invariant [0]) ext (heap xs ys) v (.data 0 [] [↑xs.length + ↑ys.length]) :=
  (application xs ys).preserves Linear.trusted (any_client _ _) (covered xs ys)
    (clean xs ys _) (inputs xs ys _) run' (fun _ => 0)

end InvarGenT.Indexed.Append

namespace InvarGenT.Indexed.Append
open Runtime
variable (xs ys : List Int)

theorem exact_length {inv t zs} (value : Has inv ext (heap xs ys) (.seq zs) t) :
    t = listTy zs := by
  induction zs generalizing t with
  | nil =>
    have node := value.observe
    rw [heap] at node
    cases node with
    | block idx τ guard _ =>
      have eq : (0 : Int) = idx := guard.1
      rw [← eq]
      rfl
  | cons a as ih =>
    have node := value.observe
    rw [heap] at node
    cases node with
    | block idx τ guard children =>
      have tail := ih (children ⟨1,by decide⟩)
      change Ty.data 0 [] [τ 2] = Ty.data 0 [] [↑as.length] at tail
      have key := (List.cons.inj (Ty.data.inj tail).2.2).1
      have eq : τ 2 + 1 = idx := guard.1
      rw [← eq,key]
      rfl

theorem represented {inv v i}
    (value : Has inv ext (heap xs ys) v (.data 0 [] [i])) :
    ∃ zs, v = .seq zs ∧ i = (zs.length : Int) := by
  cases v with
  | seq zs =>
    have eq := exact_length xs ys value
    exact ⟨zs,rfl,(List.cons.inj (Ty.data.inj eq).2.2).1⟩
  | _ =>
    have node := value.observe
    rw [heap] at node
    cases node

theorem result_length {v} (ev : Eval (heap xs ys) effects (start xs ys)
    (application xs ys).program v) :
    ∃ zs, v = .seq zs ∧ zs.length = xs.length + ys.length := by
  obtain ⟨zs,eq,len⟩ := represented xs ys (length_guarantee xs ys ev)
  exact ⟨zs,eq,by omega⟩

end InvarGenT.Indexed.Append
