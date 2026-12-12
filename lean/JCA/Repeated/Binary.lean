import JCA.Repeated.Reverse

namespace JCA.Repeated.Rules
open Binary Binary.Signature

variable {G : Type} {L : Layout (G ⊕ Unit)} {k h : Nat} (R : Rules L k)

def leftExpr (t : Source L (Fin h)) (j : Port k) : Bin (Fin h) :=
  match Column.ofIndex j with
  | .enter i => constTree (cut L (mode i) (R.left i))
  | .leave _ => .a
  | .tail => cell L () (encode L (fun x => .hole x) t) .a

def goalExpr (s : Source L (Fin h)) : Bin (Option (Fin h)) :=
  cell L () (encode L (fun x => .hole (some x)) s) (.hole none)

/-- A genuine request over one binary letter and one constant. The
    ground column is fixed even when both goal terms vary. -/
def request (s t : Source L (Fin h)) : Request arity h (k+k+1) where
  left j := embed (R.leftExpr t j)
  right j := ground (R.rcall j)
  target := embed (goalExpr s)

theorem left_sub (t : Source L (Fin h)) (j : Port k) (d : Fin h → Raw) :
    (R.leftExpr t j).sub d = R.lcall (encode L d t) j := by
  unfold leftExpr lcall
  cases Column.ofIndex j <;> simp [leftAt,cell_sub,encode_sub,BinaryJCA.Tree.sub]

theorem goal_sub (s : Source L (Fin h)) (d : Fin h → Raw) (z : Raw) :
    (goalExpr s).sub (withResult d z) = cell L () (encode L d s) z := by
  rw [goalExpr,cell_sub,encode_sub]
  rfl

theorem request_ask (s t : Source L (Fin h)) (d : Fin h → Raw) :
    (R.request s t).ask (fun x => ground (d x)) =
      fun j => ground (R.lcall (encode L d t) j) := by
  funext j
  rw [Request.ask,request,evaluate,R.left_sub]

theorem request_result (s t : Source L (Fin h)) (d : Fin h → Raw) (z : Raw) :
    (R.request s t).result (fun x => ground (d x)) (ground z) =
      ground (cell L () (encode L d s) z) := by
  have eq : withResult (fun x => ground (d x)) (ground z) =
      fun x => ground (withResult d z x) := by funext x; cases x <;> rfl
  rw [Request.result,request,eq,evaluate,goal_sub]

theorem request_iff (s t : Source L (Fin h)) :
    (R.request s t).Solvable ↔ R.Encoded s t := by
  constructor
  · rintro ⟨d,z,b,left,right⟩
    subst z
    let raw := fun x => back (d x)
    refine ⟨raw,fun _ => one_back _,reify b,one_reify _,?_⟩
    have same : ground ((reify b).sub (R.lcall (encode L raw t))) =
        ground (cell L () (encode L raw s) ((reify b).sub R.rcall)) := by
      rw [← evaluate,← R.request_ask s,← R.request_result s t,← evaluate]
      simpa only [raw,ground_back,embed_reify] using left
    have ok (u : Source L (Fin h)) : One (encode L raw u) :=
      one_encode (fun _ => one_back _) u
    have l := one_sub (one_reify b) (fun j _ => R.one_lcall (ok t) j)
    have r := (one_cell (L := L) () _ _).mpr
      ⟨ok s,one_sub (one_reify b) (fun j _ => R.one_rcall j)⟩
    simpa only [back_ground l,back_ground r] using congrArg back same
  · rintro ⟨d,_,body,_,eq⟩
    refine ⟨fun x => ground (d x),ground (body.sub R.rcall),embed body,?_,evaluate _ _⟩
    rw [request_ask,request_result,evaluate,eq]

end JCA.Repeated.Rules
