import InvarGenT.Progress.Outcome

namespace InvarGenT.Progress

/-- The residual call after reading the two arguments of each comparison. -/
def pairChoices {V : Type} (yes no : Outcome V) (left right : Option Unit) : Outcome V :=
  let tryRow (result : Option Unit) (arm) :=
    Outcome.first (n := 1) (fun _ => Outcome.value result) >>= fun
      | none => arm >>= fun v => .value (some v)
      | some () => .value none
  Outcome.first (n := 2) (fun i =>
    if i.val = 0 then tryRow left yes else tryRow right no) >>= fun
      | none => .unmatched
      | some v => .value v

end InvarGenT.Progress
