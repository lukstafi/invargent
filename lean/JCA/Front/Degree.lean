import JCA.Front.Prepare

namespace JCA.Front
open DAG Polynomial

variable {f g : Nat → Nat}

private def scan (a : Growth f) (b : Growth g) :
    Growth (fun l => scanCost (f l) (g l)) :=
  plus (times a (plus b (constant 1))) (constant 1)

private def loop (b : Growth f) : Growth (fun l => visits l (f l)) :=
  plus (plus linear (constant 1)) (scan linear b)

private def verts : Growth vertexCost :=
  plus (loop (constant 1)) (scan linear (constant 1))

private def connections : Growth arcCost :=
  plus (loop (scan linear (constant 1))) (scan linear (constant 1))

private def graph : Growth graphCost :=
  let v := plus linear linear
  let d := plus linear (times linear linear)
  let p := scan v (scan v (constant 37))
  let q := scan linear (constant 2)
  plus connections (plus verts (plus (plus d (constant 1))
    (plus q (plus (scan linear q) (plus (scan d p) p)))))

private def choose : Growth chooseCost :=
  let grid := scan linear (scan linear (constant 2))
  plus (loop (plus grid (plus (scan linear (constant 1)) (constant 1)))) (constant 1)

private def order : Growth orderCost :=
  loop (scan linear (plus (loop (constant 2)) (constant 1)))

private def rows : Growth rowCost :=
  let d := plus (plus linear (times (constant 2) linear)) (constant 1)
  plus d (plus d graph)

private def clauses : Growth clauseCost := plus (scan linear rows) (plus order choose)
private def links : Growth guardCost := scan linear (loop (scan linear (constant 1)))
private def words : Growth wordCost :=
  let each := plus (plus (times (constant 3) linear) (times (constant 6) linear)) (constant 1)
  scan linear (plus each each)

private def front : Growth budget :=
  plus verts (plus (plus clauses (plus (plus links words) (constant 1))) (constant 1))

set_option maxRecDepth 4096 in
theorem degree (l : Nat) : budget l ≤ budget 1 * (l+1)^5 := front.le l

end JCA.Front
