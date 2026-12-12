import InvarGenT.Evaluation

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
