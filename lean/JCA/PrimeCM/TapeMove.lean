import JCA.PrimeCM.TapePop
import JCA.PrimeCM.TapePush

namespace JCA.PrimeCM.Tape
open Turing

variable {Q A : Type} [DecidableEq A]
  (M : Machine Q A) (letters : Binary.Cover A)

def scanned (x : Window Q A) : Label Q letters :=
  match Window.read M x with
  | none => .halt
  | some (q,b,d) => .push q d (digit letters b)

def after (x : Window Q A) (s : Label Q letters) : Counter.Config (Label Q letters) :=
  ⟨s,(codec letters).pack x.left,(codec letters).pack x.right.tail,0⟩

theorem scan (x : Window Q A) :
    Steps M letters (pack letters x) (after letters x (scanned M letters x)) :=
  pop M letters x.state false x.right ((codec letters).pack x.left)

theorem move (x : Window Q A) (q : Q) (b : A) (d : Dir) :
    Steps M letters (after letters x (.push q d (digit letters b)))
      (pack letters (x.move M.blank q b d)) := by
  cases d with
  | right => exact push M letters q .right b x.left ((codec letters).pack x.right.tail)
  | stay => exact push M letters q .stay b x.right.tail ((codec letters).pack x.left)
  | left =>
    have write := push M letters q .left b x.right.tail ((codec letters).pack x.left)
    have back := pop M letters q true x.left ((codec letters).pack (b::x.right.tail))
    have copy := push M letters q .stay (Window.top M.blank x.left) (b::x.right.tail)
      ((codec letters).pack x.left.tail)
    exact (write.trans back).trans copy

theorem step {x : Window Q A} {q b d} (h : Window.read M x = some (q,b,d)) :
    Steps M letters (pack letters x) (pack letters (x.move M.blank q b d)) := by
  have r := scan M letters x
  rw [scanned,h] at r
  exact r.trans (move M letters x q b d)

theorem stop {x : Window Q A} (h : Window.read M x = none) :
    (compile M letters).Halts (pack letters x) := by
  have r := scan M letters x
  rw [scanned,h] at r
  exact r.accept (.done rfl)

end JCA.PrimeCM.Tape
