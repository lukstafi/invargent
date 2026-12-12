import InvarGenT.Indexed.Store

namespace InvarGenT.Runtime

theorem Eval.unguarded {V : Type} {heap : Heap V} {calls : Calls V}
    {ρ f a fn arg saved n} {p : Fin n → Pat}
    {l r : Fin n → Fin 0 → Expr} {e : Fin n → Expr}
    (i : Fin n) {vs v}
    (func : Eval heap calls ρ f fn) (input : Eval heap calls ρ a arg)
    (get : heap fn = .closure saved (.abs p (fun _ => 0) l r e))
    (arm : Matches heap (p i) arg vs)
    (go : Eval heap calls (saved.extend vs) (e i) v) :
    Eval heap calls ρ (.app f a) v :=
  .apply (u := Fin.elim0) (w := Fin.elim0) (s := Fin.elim0) (t := Fin.elim0)
    (m := fun _ => 0) i func input get arm
    (fun j => Fin.elim0 j) (fun j => Fin.elim0 j) (fun j => Fin.elim0 j) go

end InvarGenT.Runtime

namespace InvarGenT.Indexed.Append
open Runtime

variable (xs ys : List Int)

def inner (zs us : List Int) : Store Addr :=
  ((saved xs ys).extend (bindings zs)).extend [(3,.seq us)]

theorem partial_call {ρ : Store Addr} {f a} (zs : List Int)
    (func : Eval (heap xs ys) effects ρ f .recFn)
    (arg : Eval (heap xs ys) effects ρ a (.seq zs)) :
    Eval (heap xs ys) effects ρ (.app f a) (.after zs) := by
  have get : heap xs ys .recFn = .closure (saved xs ys) body.erase := rfl
  simp only [body,Code.erase] at get
  cases zs with
  | nil =>
    refine .unguarded 0 (vs := []) func arg get ?_ ?_
    · exact .block (k := nil.ctor) (fields := Fin.elim0) (vs := Fin.elim0)
        rfl (fun i => Fin.elim0 i)
    · exact .closure rfl
  | cons a as =>
    refine .unguarded 1 (vs := bindings (a::as)) func arg get ?_ ?_
    · exact .block (k := cons.ctor) (fields := fields a as)
        (vs := fun i => [(i.val+1,fields a as i)]) rfl (fun _ => .bind ..)
    · exact .closure rfl

theorem full_call (zs us : List Int) {ρ : Store Addr} {f a b}
    (func : Eval (heap xs ys) effects ρ f .recFn)
    (arg : Eval (heap xs ys) effects ρ a (.seq zs))
    (other : Eval (heap xs ys) effects ρ b (.seq us)) :
    Eval (heap xs ys) effects ρ (.app (.app f a) b) (.seq (zs ++ us)) := by
  induction zs generalizing ρ f a b with
  | nil =>
    have get : heap xs ys (.after []) =
      .closure ((saved xs ys).extend []) (receive (.var 3 [])).erase := rfl
    simp only [receive,Code.erase] at get
    exact .unguarded 0 (partial_call xs ys _ func arg) other get (.bind 3 _) (.var 3)
  | cons head as ih =>
    have get : heap xs ys (.after (head :: as)) =
      .closure ((saved xs ys).extend (bindings (head :: as))) (receive step).erase := rfl
    simp only [receive,Code.erase] at get
    refine .unguarded 0 (partial_call xs ys _ func arg) other get (.bind 3 _) ?_
    change Eval _ _ (inner xs ys (head::as) us) step.erase _
    refine .block (k := cons.ctor) (ws := fields head (as ++ us)) ?_ rfl
    intro i
    have : i.val < 2 := i.isLt
    by_cases zero : i.val = 0
    · have eq : i = ⟨0,by decide⟩ := Fin.ext zero
      subst i
      exact .var 1
    · have eq : i = ⟨1,by decide⟩ := Fin.ext (by simp; omega)
      subst i
      exact ih (ρ := inner xs ys (head::as) us) (.var 0) (.var 2) (.var 3)

theorem execute (a b : Int) :
    Eval (heap xs ys) effects (start xs ys) (job a b).program (.seq (xs ++ ys)) :=
  .letRec (u := .recFn) (.closure rfl) (full_call xs ys xs ys (.var 0) (.var 4) (.var 5))

end InvarGenT.Indexed.Append
